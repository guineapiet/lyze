#![forbid(unsafe_code)]
#![deny(
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable
)]

pub mod instrument;
pub mod schema;

use lyze_hir::{HirSourceMap, HirUnit};
use lyze_types::UnitInferenceResult;

pub use schema::{
    BigIntIntervalDesc, BoundDesc, NumIntervalDesc, PropDesc, RefinedNumLenDesc, TypeDescriptor,
    WitnessManifest,
};

#[derive(Clone, Debug)]
pub struct WitnessUnit {
    pub unit_id: u32,
    pub instrumented_code: String,
    pub manifest: WitnessManifest,
}

impl WitnessUnit {
    pub fn manifest_json(&self) -> Result<String, serde_json::Error> {
        serde_json::to_string(&self.manifest)
    }
}

pub fn compile_witness_module(
    unit_id: u32,
    src: &str,
    hir: &HirUnit,
    sm: &HirSourceMap,
    res: &UnitInferenceResult,
) -> WitnessUnit {
    let inst = instrument::instrument_source(unit_id, src, hir, sm, res);
    let manifest = schema::build_manifest(unit_id, hir, sm, res, inst.wrapped_expr_count);
    WitnessUnit {
        unit_id,
        instrumented_code: inst.code,
        manifest,
    }
}
