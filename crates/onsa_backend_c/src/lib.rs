//! C11 backend (M4: T4-1 `onsa.h`, T4-2 Core → C, T4-3 flow API and export
//! wrappers; W2-09: the public and the internal runtime header, the flags). Pure: it turns a [`onsa_core::Module`] into strings, so it
//! builds for `wasm32` and the driver does the file I/O and compiling (T4-5).
//!
//! Shape of the output (D-10):
//!
//! - one translation unit per package; every internal function is
//!   `static inline` and named by its qualified name with `.` → `__`
//!   (`dsp__voice__tick`), monomorphized names keep their `__`;
//! - `[T; N]` becomes `typedef struct { T a[N]; } onsa__arr_<T>_<N>` so arrays
//!   are values; tuples and enums become structs (enums: a tag and a union);
//! - a function returning an aggregate takes an output pointer first
//!   (`sret`, spec §12.7); borrowed aggregates are `const T*`, `inout` is
//!   `T*`, scalars go by value;
//! - the `.c` starts with a comment of the flags it needs and includes the
//!   internal header `onsa__runtime.h`, which checks the flags (`#error`) and
//!   turns contraction off for the compilers that know the STDC pragma; the
//!   headers of a host read the public `onsa.h` alone (spec §13.4, §14.2,
//!   S-53, S-54);
//! - every `F32` operation is wrapped in `(float)`; a `@fp(relaxed)` function
//!   is relaxed by the runtime's marks (`ONSA__FP_RELAXED_FN`,
//!   `ONSA__FP_RELAXED_BODY`), spec §15.5, S-287;
//! - only what is reachable from the exported flows and functions is
//!   emitted; `render` and tests never reach C (they need `Buf`, D-08).

mod emit;
mod export;
mod names;
mod prims;

use onsa_core::Module;
use onsa_core::export::{ExportPlan, PanicMode};
use onsa_diag::unsupported::Feature;
use onsa_diag::{Diagnostic, Span, Stage};

/// The public runtime header (spec §14.2, S-53): the types and the ABI
/// version a host reads through the header of a package. The same text for
/// every package and target.
pub const PUBLIC_HEADER: &str = include_str!("../../../runtime/c/onsa.h");
/// Its file name, as the headers of the packages include it.
pub const RUNTIME_HEADER_NAME: &str = "onsa.h";

/// The driver defines this host macro for targets without an OS (§14.2).
pub const NO_TLS: &str = "ONSA_NO_TLS";
/// Together with the names in PUBLIC_HEADER, these are the public runtime names.
#[cfg(test)]
const HOST_MACROS: [&str; 4] = ["ONSA_PANIC_HANDLER", NO_TLS, "ONSA_FP_CONTRACT_OFF", "ONSA_ALLOW_INEXACT_FP"];

/// The source of the internal runtime header that only the generated `.c`
/// includes (T4-1, S-53): [`internal_header`] writes the constants of
/// `onsa_core` into it.
const INTERNAL_HEADER_SOURCE: &str = include_str!("../../../runtime/c/onsa__runtime.h");
/// Its file name, as the generated `.c` includes it.
pub const INTERNAL_HEADER_NAME: &str = "onsa__runtime.h";
/// The line of [`INTERNAL_HEADER_SOURCE`] that [`internal_header`] replaces.
const CONSTANTS_MARKER: &str = "/* @onsa-core-constants@ */";

/// How many times `needle` occurs in `hay` (for the check of the marker at
/// compile time).
const fn occurrences(hay: &str, needle: &str) -> usize {
    let (h, n) = (hay.as_bytes(), needle.as_bytes());
    let mut count = 0;
    let mut i = 0;
    while i + n.len() <= h.len() {
        let mut j = 0;
        while j < n.len() && h[i + j] == n[j] {
            j += 1;
        }
        if j == n.len() {
            count += 1;
            i += n.len();
        } else {
            i += 1;
        }
    }
    count
}

// The marker is in the internal header exactly once: the build of the
// compiler stops otherwise, so a header without the constants is never written.
const _: () = assert!(occurrences(INTERNAL_HEADER_SOURCE, CONSTANTS_MARKER) == 1);
const _: () = assert!(occurrences(PUBLIC_HEADER, CONSTANTS_MARKER) == 0);

/// The internal runtime header, `onsa__runtime.h`, as the backend writes it:
/// its source with the values the backends share written from `onsa_core`
/// (plan D-15), so the C and the interpreter read one definition.
pub fn internal_header() -> String {
    use onsa_core::prim::{NAN_BITS_F32, NAN_BITS_F64};
    let constants = format!(
        "/* to_bits() of a NaN (spec §3.4, S-106): the Core's prim::NAN_BITS_F32 / _F64 */\n\
         #define ONSA__NAN_BITS_F32 UINT32_C({NAN_BITS_F32:#010X})\n\
         #define ONSA__NAN_BITS_F64 UINT64_C({NAN_BITS_F64:#018X})"
    );
    INTERNAL_HEADER_SOURCE.replacen(CONSTANTS_MARKER, &constants, 1)
}

/// The compiler flags the generated C needs (spec §13.4) from a compiler
/// like GCC or Clang, and from MSVC: what `onsa build` passes for a target
/// (with the flags of its architecture and the optimization level) and what
/// the first comment of the generated `.c` lists.
pub const FP_CFLAGS: &[&str] = &["-std=c11", "-ffp-contract=off", "-fno-fast-math"];
pub const FP_CFLAGS_MSVC: &[&str] = &["/std:c11", "/fp:strict"];

fn panic_define(mode: PanicMode) -> &'static str {
    match mode {
        PanicMode::Poison => "ONSA__PANIC_POISON",
        PanicMode::Trap => "ONSA__PANIC_TRAP",
        PanicMode::Reset => "ONSA__PANIC_RESET",
        PanicMode::Halt => "ONSA__PANIC_HALT",
    }
}

/// Source positions for panic messages, when the caller can map spans.
pub type Locator = Box<dyn Fn(Span) -> (String, u32)>;

/// What to emit and how (manifest `[export]` and the target, spec §15.3).
pub struct EmitOptions {
    pub package: String,
    /// The C prefix of the exported names (`[export] prefix`, §14.2): none
    /// in a build without exports, which reads no prefix ([`Self::prefix`]).
    pub prefix: Option<String>,
    /// Flush subnormals at exported entries (`strict-ftz`, §15.5).
    pub fp_ftz: bool,
    /// `panic_messages = false` strips the message strings (spec §9.2).
    pub panic_messages: bool,
    /// The section for constants marked `@mem(hot)` (§12.4).
    pub hot_section: Option<String>,
    /// Maps a span to `(file, line)` for panic locations; absent → `("", 0)`.
    pub locate: Option<Locator>,
    /// The compiler flags of the target (spec §13.4), for the first comment
    /// of the `.c`; [`FP_CFLAGS`] when nothing is chosen.
    pub cflags: Vec<String>,
}

impl Default for EmitOptions {
    fn default() -> Self {
        EmitOptions {
            package: "onsa".into(),
            prefix: None,
            fp_ftz: false,
            panic_messages: true,
            hot_section: None,
            locate: None,
            cflags: FP_CFLAGS.iter().map(|f| f.to_string()).collect(),
        }
    }
}

impl EmitOptions {
    /// The prefix of the exported names: a build with exports has one (the
    /// manifest's E1104 stops one without, S-832).
    pub(crate) fn prefix(&self) -> &str {
        self.prefix.as_deref().unwrap_or_else(|| onsa_diag::internal::bug(None, "an export without a `prefix`"))
    }

    /// Plan the exports of the package (§14.2).
    pub fn plan(&self, module: &Module, panic: PanicMode, alloc: bool) -> ExportPlan {
        let names = onsa_core::export::ExportNames::from_core(module, self.prefix.as_deref(), alloc);
        onsa_core::export::plan(module, panic, names)
    }
}

impl std::fmt::Debug for EmitOptions {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("EmitOptions")
            .field("package", &self.package)
            .field("prefix", &self.prefix)
            .field("fp_ftz", &self.fp_ftz)
            .field("panic_messages", &self.panic_messages)
            .field("hot_section", &self.hot_section)
            .field("cflags", &self.cflags)
            .finish()
    }
}

/// The generated files. Empty for a package without exports (§14.2).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CUnit {
    /// The plan's prefix, present exactly when this package exports items.
    pub export_prefix: Option<String>,
    /// `<prefix><package>.c`
    pub source: String,
    /// `(file name, contents)` — one `<prefix><package>.h` for all exports.
    pub headers: Vec<(String, String)>,
    /// `onsa.h`: the public runtime header ([`PUBLIC_HEADER`]), the one a host
    /// reads (not the runtime of the generated code, which is `internal_header`).
    pub runtime_header: String,
    /// `onsa__runtime.h`, the internal runtime header ([`internal_header`]).
    pub internal_header: String,
    /// The C API of each exported flow, as the backend named it.
    pub flows: Vec<FlowApi>,
    /// The C API of each exported function (`@export`), as the backend named it.
    pub fns: Vec<FnApi>,
}

/// The names of an exported flow's C API (spec §11.6, §14.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlowApi {
    /// Qualified flow name (`voice.voice`).
    pub flow: String,
    /// The prefix of every name of the API (`onsa_voice`: `onsa_voice_init`, `onsa_voice_params`).
    pub symbol: String,
    /// The package header (`vc_voice.h`).
    pub header: String,
    /// The fields of `<symbol>_config`, in order, when present.
    pub config_fields: Option<Vec<ApiField>>,
    /// The fields of `<symbol>_params`, in order, when present.
    pub params_fields: Option<Vec<ApiField>>,
    /// The sample arguments between the optional parameters and `frames`.
    pub process_args: ProcessArgs,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProcessArgs {
    pub input: Option<IoShape>,
    pub output: Option<IoShape>,
}

impl ProcessArgs {
    /// All signals in declaration order, inputs first.
    pub fn iter(&self) -> impl Iterator<Item = &IoArg> {
        self.input.iter().chain(&self.output).flat_map(IoShape::signals)
    }
}

/// A struct output keeps its public type even with just one field (§14.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IoShape {
    Single(IoArg),
    Struct { c_type: String, fields: Vec<IoArg> },
}

impl IoShape {
    pub fn signals(&self) -> &[IoArg] {
        match self {
            Self::Single(a) => std::slice::from_ref(a),
            Self::Struct { fields, .. } => fields,
        }
    }
}

/// A scalar value of the API: a field of a struct or an argument.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ApiField {
    /// The Onsa name (an input of the flow, a parameter of the function).
    pub name: String,
    /// Its C identifier.
    pub c_name: String,
    /// Its C type (`float`, `int32_t`).
    pub c_type: String,
}

/// One signal of `<p>_process`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IoArg {
    /// The Onsa name: the `sample` input, or the output (`out`, or a field of a struct output).
    pub name: String,
    /// The C parameter or field name.
    pub c_name: String,
    /// The C type of an element.
    pub c_type: String,
    /// `Some(n)`: `[Span[T]; n]`, an array of `n` channel pointers.
    pub planar: Option<u32>,
    pub output: bool,
}

/// The C API of an exported function (spec §14.2).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnApi {
    /// Qualified name (`util.version`).
    pub fn_: String,
    /// Its C name (`vc_version`).
    pub symbol: String,
    /// The header that declares it (`vc_util.h`).
    pub header: String,
    /// The parameters, in order.
    pub params: Vec<FnParam>,
    /// The C argument order from the export plan.
    pub c_args: Vec<onsa_core::export::FnCArg>,
    /// The C type of the returned value; `None` for a function without one.
    pub ret: Option<String>,
}

/// A parameter of an exported function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnParam {
    pub field: ApiField,
    pub kind: FnParamKind,
}

pub use onsa_core::export::FnParamKind;

impl CUnit {
    pub fn stem(prefix: &str, package: &str) -> String {
        format!("{prefix}{package}")
    }

    pub fn source_name(prefix: &str, package: &str) -> String {
        format!("{}.c", Self::stem(prefix, package))
    }

    /// The headers a host includes (spec §14.2), as `(file name, text)`: the
    /// runtime header and the package header. The internal header (S-53) is not
    /// one of them.
    pub fn public_headers(&self) -> Vec<(&str, &str)> {
        if self.export_prefix.is_none() {
            return Vec::new();
        }
        let mut v = vec![(RUNTIME_HEADER_NAME, self.runtime_header.as_str())];
        v.extend(self.headers.iter().map(|(n, t)| (n.as_str(), t.as_str())));
        v
    }

    /// Every file of the unit, as `(file name, text)`, in the order a build
    /// writes them: the runtime headers, the package header, the `.c` last
    /// (spec §14.2: `kind = "source"` writes the internal header too).
    pub fn files(&self, opts: &EmitOptions) -> Vec<(String, String)> {
        let Some(prefix) = &self.export_prefix else { return Vec::new() };
        let mut v = vec![
            (RUNTIME_HEADER_NAME.to_string(), self.runtime_header.clone()),
            (INTERNAL_HEADER_NAME.to_string(), self.internal_header.clone()),
        ];
        v.extend(self.headers.iter().cloned());
        v.push((Self::source_name(prefix, &opts.package), self.source.clone()));
        v
    }
}

/// The C spelling of a scalar type at the API boundary (`float`, `int32_t`,
/// `bool`), as the headers write it; `None` for a type that is not a scalar.
/// For the tools that drive the API (the conformance harness).
pub fn scalar_c(ty: &onsa_core::TyKind) -> Option<&'static str> {
    names::scalar_c(ty)
}

/// The C identifier of an Onsa name (a field of `<flow>_params`), as the
/// headers write it.
pub fn c_ident(name: &str) -> String {
    name.to_owned()
}

/// E0200 for `feature` (S-224), with the details its phrase takes.
pub(crate) fn unsupported(span: Span, feature: Feature, details: &[&str]) -> Diagnostic {
    feature.diagnostic(Stage::Build, span, details)
}

/// Emit the C translation unit and headers for `module`: what
/// [`onsa_core::export::roots`] reach ([`onsa_core::reach`]). `module` is the Core after
/// compile-time evaluation: every constant has its value, and `graph` is the
/// one lowering made before the folds (§15.2).
pub fn emit(module: &Module, plan: &ExportPlan, opts: &EmitOptions) -> Result<CUnit, Vec<Diagnostic>> {
    emit::emit_unit(module, plan, opts)
}

#[cfg(test)]
mod tests;
