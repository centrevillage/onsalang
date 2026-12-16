//! Compare the two records of every evaluated constant (§6.6), including
//! independent successes in packages with errors. Remove with the trees (C1c).

use onsa_core::values::{ValueId, ValueNode};
use onsa_core::{
    CTy, Expr, ExprKind, FloatKind, InterpRoots, Lit, LowerFailure, LowerOptions, Module, SoftFor, TyKind,
};
use onsa_driver::Loaded;
use onsa_sema::{Analysis, Package};

fn literal(m: &Module, ty: CTy, bits: u64) -> Lit {
    match *m.tys.kind(ty) {
        TyKind::Int(k) => Lit::Int(onsa_interp::value::wrap_int(k, bits.into())),
        TyKind::Float(FloatKind::F32) => Lit::F32(f32::from_bits(bits as u32)),
        TyKind::Float(FloatKind::F64) => Lit::F64(f64::from_bits(bits)),
        TyKind::Bool => Lit::Bool(bits != 0),
        TyKind::Char => Lit::Char(char::from_u32(bits as u32).unwrap()),
        TyKind::Unit => Lit::Unit,
        _ => panic!("unexpected scalar type {ty:?}"),
    }
}

// Debug of a literal preserves the sign of zero and ignores the payload of a NaN.
fn recorded(m: &Module, v: ValueId) -> String {
    let t = &m.values;
    let ty = t.ty(v);
    let text = match t.node(v) {
        ValueNode::Scalar(x) => format!("{:?}", literal(m, ty, *x)),
        ValueNode::Fn(f) => format!("{f:?}"),
        ValueNode::Scalars(_) => {
            let TyKind::Array(e, n) = *m.tys.kind(ty) else { panic!() };
            (0..n as usize).map(|i| format!("{e:?}({:?})", literal(m, e, t.scalar(v, i)))).collect()
        }
        ValueNode::Parts(xs) => xs.iter().map(|&x| recorded(m, x)).collect(),
        ValueNode::Variant(tag, xs) => format!("#{tag}{}", xs.iter().map(|&x| recorded(m, x)).collect::<String>()),
        ValueNode::Repeat(x, n) => recorded(m, *x).repeat(*n as usize),
    };
    format!("{ty:?}({text})")
}

fn tree(e: &Expr) -> String {
    let text = match &e.kind {
        ExprKind::Lit(l) => format!("{l:?}"),
        ExprKind::FnRef(f) => format!("{f:?}"),
        ExprKind::Array(xs) | ExprKind::Tuple(xs) => xs.iter().map(tree).collect(),
        ExprKind::Struct { fields, .. } => fields
            .iter()
            .enumerate()
            .map(|(i, (k, x))| {
                assert_eq!(i, *k as usize);
                tree(x)
            })
            .collect(),
        ExprKind::Variant { tag, fields, .. } => format!("#{tag}{}", fields.iter().map(tree).collect::<String>()),
        _ => panic!("non-literal initializer at {:?}", e.span),
    };
    format!("{:?}({text})", e.ty)
}

fn compare(path: &str, pkg: &Package, a: &Analysis, held: Option<&onsa_sema::Held>) -> (usize, usize) {
    let opts = LowerOptions { soft: SoftFor::InterpRoots(InterpRoots::Consts), ..Default::default() };
    let mut m = match onsa_core::lower::lower_selected(pkg, a, &opts, held, Some(&mut Vec::new())) {
        Ok(m) => m,
        Err(LowerFailure::Diagnostics(_)) => return (0, 0),
        Err(e) => panic!("{path}: {e:?}"),
    };
    assert!(m.consts.iter().all(|c| c.value.is_none()));
    let cycles = m.graph.const_cycles(&m, a, pkg);
    let (failed, _) = onsa_interp::consts::evaluate(&mut m, cycles);
    assert_eq!(failed.len(), m.consts.len());
    let mut count = 0;
    for (c, bad) in m.consts.iter().zip(failed) {
        assert_eq!(c.value.is_none(), bad, "{path} {}", c.name);
        if let Some(v) = c.value {
            assert_eq!(m.values.ty(v), c.ty);
            assert_eq!(recorded(&m, v), tree(&c.init), "{path} {}", c.name);
            count += 1;
        }
    }
    (count, m.consts.len() - count)
}

#[test]
fn evaluated_constant_records_agree() {
    compare_cases(16);
}

/// [`evaluated_constant_records_agree`] over every case of `tests/spec/`.
#[test]
#[ignore = "heavy: every case of `tests/spec/` lowered and evaluated; the gate item `heavy` runs it"]
fn heavy_evaluated_constant_records_agree() {
    compare_cases(1);
}

/// One case of each `step`, in the order of their paths.
fn compare_cases(step: usize) {
    onsa_diag::stack::run(|| {
        let (std, _) = onsa_sema::fresh_std(&onsa_sema::std_files());
        let a = onsa_sema::analyze(&std);
        let (standard, bad) = compare("std", &std, &a, None);
        assert!(standard > 0 && bad == 0, "std {standard} values, {bad} failed");
        let (cases, errors) = onsa_tests::case::collect(&onsa_tests::case::repo_root());
        assert!(errors.is_empty(), "{errors:?}");
        let (mut values, mut failed, mut packages) = (0, 0, 0);
        for c in cases.into_iter().filter(|c| c.path.starts_with("tests/spec/")).step_by(step) {
            let input = c.setup.unwrap().input;
            let mut loaded = Loaded::from_input(input).unwrap();
            if !loaded.manifest_diagnostics().is_empty() {
                continue;
            }
            let a = onsa_driver::analyze_loaded(&mut loaded).unwrap();
            let held = (!a.diagnostics.is_empty()).then(|| a.analysis.held());
            let (n, bad) = compare(&c.path, &a.pkg, &a.analysis, held.as_ref());
            packages += usize::from(n > 0);
            values += n;
            failed += bad;
        }
        eprintln!("std {standard}, spec {values} in {packages} packages, {failed} failed constants");
        assert!(values > 0 && failed > 0);
    })
}
