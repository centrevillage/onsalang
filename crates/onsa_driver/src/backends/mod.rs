//! Compare completed renders of the selected tests (§13.4, S-308, S-1431).
mod c;
pub mod wire;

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
pub fn check_host_fp(fp: onsa_interp::FpMode) -> Result<(), String> {
    if fp == onsa_interp::FpMode::Strict {
        return Ok(());
    }
    let host = crate::platform(&crate::host_triple())?;
    if host.fp_arch().fp_mode(true) != Some(fp) {
        return Err("`--backends all` requires a strict-ftz target with the host's tininess rule".into());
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
}

impl Comparison {
    pub fn build(sources: &SourceMap, m: &Module, opts: &TestOptions, flows: &[usize]) -> Result<Self, CcError> {
        let mut cmp = Self::default();
        if !flows.is_empty() {
            let fp = onsa_core::reach::flow_fp(m);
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
            let mut stats = wire::Stats::default();
            let result = host.render(input).and_then(|reply| {
                wire::compare(m, ty, events, out, &reply, (!host.soft).then_some(&mut stats)).map_err(|diff| {
                    // A difference may precede a malformed tail.
                    let mut b = &reply[4..];
                    wire::read(m, ty, &mut b);
                    assert!(b.is_empty(), "trailing render bytes");
                    let note = if host.fp_ftz && host.soft {
                        ". Under strict-ftz, operations folded by the C compiler are exempt from bit agreement (§15.5)."
                    } else {
                        ""
                    };
                    format!("gives another value: {diff}{note}")
                })
            });
            if let Err(msg) = result {
                self.failure = Some(Ok(Difference { backend: "c", flow: flow.name.clone() }));
                let build = if host.soft { "C" } else { "normal build" };
                return Err(format!("the {build} of {} {msg}", flow.name));
            }
            if !host.soft {
                self.stats.entry(flow.name.clone()).or_default().add(stats);
            }
        }
        assert!(checked, "unplanned render of {}", flow.name);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
