mod builtins;
mod domain;
mod heap;
mod infer;
mod stdlib_bridge;
mod stdlib_bridge_convert;
mod stdlib_node;
mod summary;
mod trace;
mod ty;
mod type_expr;

pub use crate::builtins::{EnvKind, builtin_globals, list_properties, lookup_member_on_type};
pub use crate::domain::{
    BigIntDomain, BigIntInterval, Bound, BoundVal, CHAR_ALL, CHAR_ASCII_OTHER, CHAR_DIGIT,
    CHAR_IDENT_EXTRA, CHAR_LOWER, CHAR_NON_ASCII, CHAR_UPPER, CmpMask, Interval, NanState,
    NumDomain, StrDomain, SymbolDomain, ZeroSign,
};
pub use crate::heap::{
    AllocId, ArrayFact, CollectionFact, HasKeyWitness, HeapFact, HeapOverlay, InstanceTypestate,
    KeyLit, KeyWitness, MutabilityTier, ReduceThrow, ShapeFact, TupleCorrelation, UpperBoundEdge,
};
pub use crate::infer::{
    CaptureCertificate, EscapeHatchKind, EscapeHatchRecord, HtmlDomContext, InferOptions,
    LoopCertificate, SummaryCertificate, TryCatchCertificate, TypeDiagCode, TypeDiagnostic,
    UnitInferenceResult, UnitProofCertificate, infer_unit,
};
pub use crate::stdlib_node::{is_node_builtin_specifier, node_builtin_exports};
pub use crate::summary::{
    BddArena, BddNode, CallEvalResult, CallThrowInfo, CallbackTemporal, CompiledSummary, ErrShape,
    EscapeKind, ExportedFnSummary, GuardAtom, GuardId, GuardedThrow, HeapDelta, ParamContract,
    ParamMutation, SymBinOp, SymId, SymNode, SymUnaryOp, ThrowKind, ThrowState, Truth3,
    compile_fn_summary, eval_fn_summary, eval_fn_summary_with_this, eval_guard,
    eval_inline_add_throw, eval_inline_bigint_op_throw, eval_inline_template_throw,
};
pub use crate::trace::{EpistemicStats, FlowEvent, FlowEventKind, dynamic_reason_name};
pub use crate::ty::{
    ArityMode, CallableTy, DynamicReason, ExportArena, ExportedCallableTy, ExportedFnSig,
    ExportedNamespace, ExportedNominalDef, ExportedObjectTy, ExportedParamTy, ExportedPropTy,
    ExportedTy, FnCallKind, FnSig, MemberResolution, NominalId, NominalKey, NominalOrigin,
    ObjectTy, ParamTy, PropTy, PropVisibility, Ty, TypeId, TypeStore, export_ty,
    export_ty_with_arena, import_nominal_arena, import_ty,
};
pub use crate::type_expr::{
    DtsExportsOutput, JsDocImportSlice, infer_dts_exports, infer_dts_exports_with_imports,
    infer_dts_exports_with_imports_and_nominals, infer_typedef_exports_with_nominals,
};

#[cfg(test)]
mod tests;
