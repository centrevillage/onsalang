//! The unit: [`emit_unit`] makes the C unit of a Core module (the exports,
//! what they reach, the types, the constants and the functions in their
//! order), and the entries it starts from ([`onsa_core::export::roots`]).

use super::*;

// ------------------------------------------------------------ the unit

pub(crate) fn emit_unit(m: &Module, plan: &ExportPlan, opts: &EmitOptions) -> Result<CUnit, Vec<Diagnostic>> {
    // The C reads the normal form of the order (V-09, V-10, V-24, V-30, V-31), not checked again here.
    if m.form != onsa_core::verify::Form::Normal {
        onsa_diag::internal::bug(None, "internal C backend error: a Core not in the normal form of the order");
    }
    let mut diags = Vec::new();
    let mut cx = Cx {
        m,
        opts,
        names: TypeNames::new(m),
        short: short_variants(m),
        fn_names: HashMap::new(),
        const_names: HashMap::new(),
        consts_named: BTreeSet::new(),
        facts: m.values.facts(),
        plan,
        header_params: HashMap::new(),
        guarded_names: HashMap::new(),
    };

    // 1. Exports, and what they reach ([`onsa_core::export::roots`]).
    for def in &m.consts {
        if !matches!(
            def.outcome(),
            Some(onsa_core::Outcome::Value(_) | onsa_core::Outcome::Skipped | onsa_core::Outcome::Deferred(_))
        ) {
            onsa_diag::internal::bug(Some(def.span), "unevaluated constant in C backend");
        }
    }
    let roots = onsa_core::export::roots(m);
    let reach = onsa_core::reach(m, &roots);
    let (lacking, lacking_fns) = crate::prims::check(m, &roots);
    let consts = named_consts(m, &reach);

    // 2. Names of functions and constants.
    for f in &reach.fns {
        cx.fn_names.insert(*f, qualified(&m.fn_(*f).name));
    }
    for c in &consts {
        cx.const_names.insert(*c, qualified(&m.const_(*c).name));
    }
    // The guarded twins (R-167): the functions a `poison` wrapper calls after
    // its `setjmp`, named here with the other names so that no name of the
    // unit is taken twice (a function of the source may be called `f__guarded`).
    if plan.panic == PanicMode::Poison {
        let mut called: Vec<FnId> = plan.fns.iter().map(|e| e.fn_).collect();
        for e in &plan.flows {
            let f = &m.flows[e.flow].fns;
            called.extend([f.init].into_iter().chain(f.process));
        }
        let mut taken: HashSet<String> = cx.fn_names.values().chain(cx.const_names.values()).cloned().collect();
        taken.extend(m.types.iter().map(|t| qualified(&t.name)));
        for f in called {
            if cx.guarded_names.contains_key(&f) {
                continue;
            }
            let base = format!("{}{GUARDED_SUFFIX}", cx.fn_name(f));
            let mut name = base.clone();
            let mut n = 1;
            while taken.contains(&name) {
                name = format!("{base}_{n}");
                n += 1;
            }
            taken.insert(name.clone());
            cx.guarded_names.insert(f, name);
        }
    }
    // Exported states keep the public tag; exported params come from the header.
    for e in &plan.flows {
        let f = &m.flows[e.flow].fns;
        cx.names.tags.insert(f.state, e.symbol.clone());
        cx.header_params.insert(f.params, format!("{}_params", e.symbol));
    }

    // 3. Register every type the unit needs (dependency order falls out),
    //    and the pairs of `narrow_from` the runtime instantiates; of each
    //    synthetic type, the item that registered it first, where an E0200
    //    of it is ([`type_def`]).
    let (mut first, mut seen) = (HashMap::new(), cx.names.order.len());
    let mut item = |cx: &Cx, span: Span| {
        for e in &cx.names.order[seen..] {
            if let Entry::Synth(t, _) = e {
                first.insert(*t, span);
            }
        }
        seen = cx.names.order.len();
    };
    for c in &consts {
        cx.names.name(m.const_(*c).ty);
        item(&cx, m.const_(*c).span);
    }
    let mut narrows: Vec<(IntKind, IntKind)> = Vec::new();
    for f in &reach.fns {
        let def = m.fn_(*f);
        for p in &def.params {
            cx.names.name(p.ty);
        }
        cx.names.name(def.ret);
        for l in &def.locals {
            cx.names.name(l.ty);
        }
        if let Some(b) = &def.body {
            let mut tys = Vec::new();
            built_block(b, &mut |e| {
                tys.push(e.ty);
                if let ExprKind::Prim { prim: Prim::NarrowParts { from, to }, .. } = &e.kind
                    && !narrows.contains(&(*from, *to))
                {
                    narrows.push((*from, *to));
                }
            });
            for t in tys {
                cx.names.name(t);
            }
        }
        item(&cx, def.span);
    }
    for e in &plan.flows {
        let f = &m.flows[e.flow].fns;
        cx.names.def(f.state);
        cx.names.def(f.config);
        cx.names.def(f.params);
    }

    // 4. Headers (T4-3) and the translation unit.
    let mut headers = Vec::new();
    let mut flows = Vec::new();
    let mut wrappers = Vec::new();
    for e in &plan.flows {
        match crate::export::header(&mut cx, e) {
            Ok((h, parts)) => {
                let header = format!("{}.h", e.symbol);
                flows.push(crate::FlowApi {
                    flow: m.flows[e.flow].name.clone(),
                    symbol: e.symbol.clone(),
                    upper: e.upper.clone(),
                    header: header.clone(),
                    init_args: parts.init_args,
                    params_fields: parts.params_fields,
                    process_args: parts.process_args,
                });
                headers.push((header, h));
                wrappers.push(parts.wrappers);
            }
            Err(d) => {
                // A bad argument name is reported in both the header and the wrapper.
                wrappers.push(Err(d.clone()));
                diags.push(d);
            }
        }
    }
    let mut fns = Vec::new();
    if !plan.fns.is_empty() {
        let header = format!("{}{}.h", opts.prefix(), ident(&opts.package));
        let (h, apis, bodies) = crate::export::fn_header(&mut cx, &plan.fns, &header);
        headers.push((header, h));
        fns = apis;
        wrappers.push(Ok(bodies));
    }

    let mut out = String::new();
    // The flags the code needs head the file (spec §13.4): a build outside
    // `onsa build` reads them there.
    let _ = writeln!(
        out,
        "/* {} — generated by onsa build from package `{}`; do not edit.\n *\n \
         * Compile it with the flags of the target (spec §13.4): {}\n \
         * In a GNU mode, GCC also needs -ffp-contract=off with the define ONSA_FP_CONTRACT_OFF.\n \
         * {} stops the compile when a flag the code needs is seen to be missing; the define\n \
         * ONSA_ALLOW_INEXACT_FP removes those checks and gives up the bit-exact results. */",
        CUnit::source_name(&opts.package),
        opts.package,
        opts.cflags.join(" "),
        crate::INTERNAL_HEADER_NAME
    );
    let _ = writeln!(out, "#define {}", crate::panic_define(plan.panic));
    let _ = writeln!(out, "#include \"{}\"", crate::INTERNAL_HEADER_NAME);
    if plan.alloc {
        let _ = writeln!(out, "#include <stdlib.h>");
    }
    for (name, _) in &headers {
        let _ = writeln!(out, "#include \"{name}\"");
    }
    out.push('\n');

    // Types.
    let _ = writeln!(out, "/* ---- types ---- */");
    // Both regions of a split state can live in caller-owned byte arrays (§13.4).
    let aliases: HashSet<_> = m
        .flows
        .iter()
        .filter(|fl| m.bulk_of(m.fn_(fl.fns.init).ret).is_some())
        .flat_map(|fl| fl.states.iter().map(|x| x.0))
        .collect();
    if !aliases.is_empty() {
        out.push_str("#if defined(__GNUC__) || defined(__clang__)\n#define ONSA_ALIAS __attribute__((__may_alias__))\n#else\n#define ONSA_ALIAS\n#endif\n");
    }
    let order = cx.names.order.clone();
    for entry in &order {
        match type_def(&mut cx, entry, &first, &aliases) {
            Ok(s) => out.push_str(&s),
            Err(d) => diags.push(d),
        }
    }
    for e in &plan.flows {
        let f = &m.flows[e.flow].fns;
        let state = cx.names.defs[&f.state].clone();
        // The C compiler verifies the header's SIZE / ALIGN against the real
        // struct (spec §12.4). The `poison` jmp_buf is a wrapper local (S-26),
        // so the layout is the same on every target.
        let _ = writeln!(
            out,
            "ONSA_STATIC_ASSERT(sizeof({state}) == {}_SIZE, \"{} fast region size (spec §12.4)\");",
            e.upper, e.upper
        );
        let _ = writeln!(
            out,
            "ONSA_STATIC_ASSERT(ONSA_ALIGNOF({state}) == {}_ALIGN, \"{} alignment (spec §12.4)\");",
            e.upper, e.upper
        );
        for i in [e.marks.poisoned, e.marks.initialized] {
            let _ = writeln!(
                out,
                "ONSA_STATIC_ASSERT(offsetof({state}, {}) == {}, \"{} layout prefix (spec §12.4)\");",
                ident(&cx.fields(f.state)[i].0),
                m.layouts().offsets[f.state.0 as usize][i],
                e.upper
            );
        }
        if let Some((b, i)) = e.bulk {
            let up = &e.upper;
            let bulk = &cx.names.defs[&b];
            let ptr = ident(&cx.fields(f.state)[i].0);
            let _ =
                writeln!(out, "ONSA_STATIC_ASSERT(sizeof({bulk}) == {up}_BULK_SIZE, \"{up} bulk size (spec §12.4)\");");
            let _ = writeln!(
                out,
                "ONSA_STATIC_ASSERT(ONSA_ALIGNOF({bulk}) == {up}_BULK_ALIGN, \"{up} bulk alignment (spec §12.4)\");"
            );
            let _ =
                writeln!(out, "ONSA_STATIC_ASSERT(offsetof({state}, {ptr}) == 0, \"{up} bulk pointer (spec §12.4)\");");
        }
    }
    out.push('\n');

    // The range checks of `narrow_from` (spec §3.3), from the runtime.
    if !narrows.is_empty() {
        let _ = writeln!(out, "/* ---- narrow ---- */");
        for (from, to) in &narrows {
            let _ = writeln!(
                out,
                "ONSA_DEFINE_NARROW({}, {}, {}, {}, {}, {})",
                int_tag(*from),
                crate::names::int_c(*from),
                u8::from(from.signed()),
                int_tag(*to),
                crate::names::int_c(*to),
                u8::from(to.signed())
            );
        }
        out.push('\n');
    }

    // The definitions of the functions, first: a `const` is defined if they
    // name it (`Cx::consts_named`, R-596), of those that name a function
    // after the prototypes. The diagnostics stay in the order of the unit.
    let (mut protos, mut bodies, mut twins, mut fn_diags) = (String::new(), String::new(), String::new(), Vec::new());
    for f in reach.fns.difference(&lacking_fns) {
        let def = m.fn_(*f);
        // A panic names this function (S-67).
        let _scope = onsa_diag::internal::item_scope(def.span);
        match FnEmitter::new(&mut cx, *f).emit() {
            Ok((proto, body, twin)) => {
                let _ = writeln!(protos, "{proto};");
                bodies.push_str(&body);
                bodies.push('\n');
                if let Some(twin) = twin {
                    let _ = writeln!(twins, "{twin}");
                }
            }
            Err(d) => fn_diags.push(Diagnostic::new(
                d.stage,
                d.code,
                if d.span == no_span() { def.span } else { d.span },
                d.message,
            )),
        }
    }
    // Only names actually written count. In id order the first is the
    // representative of its whole (typed value, placement) group (§6.6, §12.4).
    let group = |c| (m.const_value(c).unwrap(), hot_section(m, opts, c).is_some());
    let mut groups = HashMap::new();
    let mut representatives = Vec::new();
    for &c in &cx.consts_named {
        if *groups.entry(group(c)).or_insert(c) == c {
            representatives.push(c);
        }
    }
    let (late, early): (Vec<_>, Vec<_>) =
        representatives.into_iter().partition(|&c| cx.facts.names_fn(m.const_value(c).unwrap()));
    out.push_str(&constants(&mut cx, &early));

    // Functions: the environments of closures, prototypes, then definitions.
    let _ = writeln!(out, "/* ---- functions ---- */");
    for f in reach.fns.iter().filter(|f| m.fn_(**f).env > 0) {
        out.push_str(&env_def(&mut cx, *f));
    }
    diags.extend(fn_diags);
    out.push_str(&protos);
    out.push('\n');
    out.push_str(&constants(&mut cx, &late));
    // NUL occurs only around constant ids (c_string escapes control bytes).
    for (i, part) in bodies.split('\0').enumerate() {
        if i % 2 == 0 {
            out.push_str(part);
        } else {
            let c = ConstId(part.parse().unwrap());
            out.push_str(&cx.const_names[&groups[&group(c)]]);
        }
    }
    if !twins.is_empty() {
        let _ = writeln!(out, "/* ---- called after the setjmp of a wrapper, never inlined there (R-167) ---- */");
        out.push_str(&twins);
        out.push('\n');
    }

    // Export wrappers; `<prefix>take_panic` is theirs (a build without exports has no prefix).
    let poison = plan.panic == PanicMode::Poison && (!plan.flows.is_empty() || !plan.fns.is_empty());
    if poison {
        out.push_str(&crate::export::take_panic(&cx));
    }
    for wrapper in wrappers {
        match wrapper {
            Ok(s) => out.push_str(&s),
            Err(d) => diags.push(d),
        }
    }

    diags.extend(lacking);
    if !diags.is_empty() {
        return Err(diags);
    }
    let take_panic = poison.then(|| crate::export::take_panic_name(opts));
    Ok(CUnit {
        source: out,
        headers,
        runtime_header: crate::PUBLIC_HEADER.to_string(),
        internal_header: crate::internal_header(),
        flows,
        fns,
        take_panic,
    })
}

// S-1378: a scalar stays out of the section, so that the C compiler can fold it (§12.4).
fn hot_section<'a>(m: &Module, opts: &'a EmitOptions, c: ConstId) -> Option<&'a str> {
    let def = m.const_(c);
    opts.hot_section.as_deref().filter(|_| def.hot && !m.tys.is_scalar(def.ty))
}

/// The C definitions of the `const`s `cs`, under their head.
fn constants(cx: &mut Cx, cs: &[ConstId]) -> String {
    let mut out = String::new();
    if cs.is_empty() {
        return out;
    }
    let _ = writeln!(out, "/* ---- constants ---- */");
    for c in cs {
        let def = cx.m.const_(*c);
        let ty = cx.names.name(def.ty);
        let init = value_init(cx, cx.m.const_value(*c).unwrap());
        // A writable section cannot mix const and non-const objects.
        let storage = match hot_section(cx.m, cx.opts, *c) {
            Some(section) => format!("__attribute__((section({})))", c_string(section)),
            None => "const".into(),
        };
        let _ = writeln!(out, "static {storage} {ty} {} = {init};", cx.const_names[c]);
    }
    out.push('\n');
    out
}

/// The `const`s the unit may name, given a name: those the reached functions
/// read, not in the values a panic shows (C writes none). Of these, the unit
/// defines the ones the functions name as written (`Cx::consts_named`,
/// R-596), so none is an unused variable (`-Wunused-const-variable`).
fn named_consts(m: &Module, reach: &onsa_core::Reach) -> BTreeSet<ConstId> {
    let mut named = BTreeSet::new();
    for &f in &reach.fns {
        if let Some(b) = &m.fn_(f).body {
            built_block(b, &mut |e| {
                if let ExprKind::Const(c) = &e.kind {
                    named.insert(*c);
                }
            });
        }
    }
    named
}
