pub(crate) mod bdd;
pub(crate) mod compile;
pub(crate) mod eval;
pub(crate) mod ir;

pub use compile::CompiledSummary;
pub use compile::callee::compile_fn_summary;
pub(crate) use compile::compile_fn_summary_with_outer_tps;
pub(crate) use eval::eval_summary_sym;
pub use eval::{
    CallEvalResult, SummaryContractViolation, Truth3, eval_fn_summary, eval_fn_summary_with_this,
    eval_guard, eval_inline_add_throw, eval_inline_bigint_op_throw, eval_inline_template_throw,
};
pub use ir::{
    BddArena, BddNode, CallThrowInfo, CallbackTemporal, ErrShape, EscapeKind, ExportedFnSummary,
    GuardAtom, GuardId, GuardedThrow, HeapDelta, ParamContract, ParamElemWrite, ParamMutation,
    SymBinOp, SymId, SymNode, SymUnaryOp, ThrowKind, ThrowState,
};
