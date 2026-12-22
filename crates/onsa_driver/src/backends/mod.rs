//! Compare completed renders of the selected tests (§13.4, S-308, S-1431).
mod c;
pub(crate) mod wasm;
pub mod wire;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backends {
    All,
    C,
    Wasm,
}

enum Build {
    Checked,
    Normal,
    Wasm { relaxed: Vec<bool>, all: bool },
}

use crate::{TestOptions, build::CcError};
use onsa_core::{FnId, Module};
use onsa_diag::SourceMap;
use std::collections::BTreeMap;

#[derive(Debug, Clone, serde::Serialize)]
pub struct Difference {
    pub backend: &'static str,
    pub flow: String,
}

/// Check the host's tininess rule before lowering (§18.2).
pub fn check_host_fp(fp: onsa_interp::FpMode, backends: Backends) -> Result<(), String> {
    if fp == onsa_interp::FpMode::Strict {
        return Ok(());
    }
    if backends == Backends::Wasm {
        return Err("`--backends wasm` cannot run on a strict-ftz target".into());
    }
    let host = crate::platform(&crate::host_triple())?;
    if host.fp_arch().fp_mode(true) != Some(fp) {
        return Err("`--backends` requires a strict-ftz target with the host's tininess rule".into());
    }
    Ok(())
}

pub(crate) fn flows(m: &Module, roots: &[FnId]) -> Vec<usize> {
    // Static reach before folding (§15.2). Checked renders are themselves
    // roots. Scanning in flow order includes each index once for binary_search.
    let mut reached = vec![false; m.fns.len()];
    for (id, _, _) in onsa_core::ItemGraph::build_sites(m, roots) {
        reached[id.0 as usize] = true;
    }
    m.flows.iter().enumerate().filter_map(|(i, f)| reached[f.fns.render?.0 as usize].then_some(i)).collect()
}

#[derive(Default)]
pub(crate) struct Comparison {
    hosts: Vec<c::Host>,
    /// An observed difference, or an environment error on restarting a host.
    pub failure: Option<Result<Difference, String>>,
    pub compared: usize,
    pub stats: BTreeMap<String, wire::Stats>,
    pub wasm_stats: BTreeMap<String, wire::Stats>,
}

impl Comparison {
    pub fn build(
        sources: &SourceMap,
        m: &Module,
        opts: &TestOptions,
        flows: &[usize],
        wasm: Option<Vec<u8>>,
    ) -> Result<Self, CcError> {
        let mut cmp = Self::default();
        if flows.is_empty() {
            return Ok(cmp);
        }
        let fp = onsa_core::reach::flow_fp(m);
        if opts.backends != Some(Backends::Wasm) {
            for soft in [true, false] {
                let selected: Vec<_> = flows
                    .iter()
                    .copied()
                    .filter(|&i| if soft { !fp[i].relaxed } else { fp[i].relaxed || !fp[i].transcendentals.is_empty() })
                    .collect();
                if !selected.is_empty() {
                    cmp.hosts.push(c::Host::build(sources, m, opts, selected, soft, &fp)?);
                }
            }
        }
        if let Some(bytes) = wasm {
            let kind = Build::Wasm {
                relaxed: fp.iter().map(|f| f.relaxed).collect(),
                all: opts.backends == Some(Backends::All),
            };
            cmp.hosts.push(c::Host::wasm(opts, flows, kind, bytes)?);
        }
        Ok(cmp)
    }

    pub fn observe(&mut self, m: &Module, r: onsa_interp::Rendered) -> Result<(), String> {
        self.compared += 1;
        self.compare(m, r.flow, r.out, &wire::request(m, &r))
    }

    pub fn compare(&mut self, m: &Module, index: usize, out: &onsa_interp::Value, input: &[u8]) -> Result<(), String> {
        let flow = &m.flows[index];
        let _scope = onsa_diag::internal::item_scope(flow.name_span);
        let ty = m.fn_(flow.fns.render.unwrap()).ret;
        let events = flow.out_per_frame.is_some();
        let mut checked = false;
        for host in &mut self.hosts {
            if host.flows.binary_search(&index).is_err() {
                continue;
            }
            // A preceding panic may have ended this host.
            host.ensure_running().inspect_err(|msg| self.failure = Some(Err(msg.clone())))?;
            checked = true;
            let (backend, label, totals) = match &host.kind {
                Build::Checked => ("c", "C", None),
                Build::Normal => ("c", "C", Some(&mut self.stats)),
                Build::Wasm { relaxed, .. } => ("wasm", "WASM", relaxed[index].then_some(&mut self.wasm_stats)),
            };
            let exact = totals.is_none();
            let mut stats = wire::Stats::default();
            let result = host.render(input).and_then(|reply| {
                wire::compare(label, m, ty, events, out, &reply, (!exact).then_some(&mut stats)).map_err(|diff| {
                    // A difference may precede a malformed tail.
                    let mut b = &reply[4..];
                    wire::read(m, ty, &mut b);
                    assert!(b.is_empty(), "trailing render bytes");
                    let note = if host.fp_ftz && exact {
                        ". Under strict-ftz, operations folded by the C compiler are exempt from bit agreement (§15.5)."
                    } else {
                        ""
                    };
                    format!("gives another value: {diff}{note}")
                })
            });
            if let Err(msg) = result {
                self.failure = Some(Ok(Difference { backend, flow: flow.name.clone() }));
                let build = if matches!(host.kind, Build::Normal) { "normal build" } else { label };
                return Err(format!("the {build} of {} {msg}", flow.name));
            }
            if let Some(totals) = totals {
                totals.entry(flow.name.clone()).or_default().add(stats);
            }
        }
        assert!(checked, "unplanned render of {}", flow.name);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
