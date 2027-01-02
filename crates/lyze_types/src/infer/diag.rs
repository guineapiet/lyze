use lyze_hir::ExprId;

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum TypeDiagCode {
    PropertyNotFound,
    NotCallable,
    WrongArity,
    TypeMismatch,
    NullableAccess,
    FloatingPromise,
    MisusedPromise,
    ImpossibleComparison,
    AlwaysThrows,
    MayThrow,
    NanArithmetic,
    ConstReassign,
    ReadonlyAssign,
    SuperBeforeThis,
    PrivateAccess,
    JsDocPrivateAccess,
    ClassRequiresNew,
    NotConstructible,
    AbstractInstantiation,
    UnboundMethod,
    CertifiedDynamicEscape,
    CertifiedGradualDowncast,
    CertifiedImpureCoercion,
    CertifiedVarianceViolation,
    CertifiedOobAccess,
    CertifiedClassInvariant,
    CannotInferType,
}

impl TypeDiagCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::PropertyNotFound => "property-not-found",
            Self::NotCallable => "not-callable",
            Self::WrongArity => "wrong-arity",
            Self::TypeMismatch => "type-mismatch",
            Self::NullableAccess => "nullable-access",
            Self::FloatingPromise => "floating-promise",
            Self::MisusedPromise => "misused-promise",
            Self::ImpossibleComparison => "impossible-comparison",
            Self::AlwaysThrows => "always-throws",
            Self::MayThrow => "may-throw",
            Self::NanArithmetic => "nan-arithmetic",
            Self::ConstReassign => "const-reassign",
            Self::ReadonlyAssign => "readonly-assign",
            Self::SuperBeforeThis => "super-before-this",
            Self::PrivateAccess | Self::JsDocPrivateAccess => "private-access",
            Self::ClassRequiresNew => "class-requires-new",
            Self::NotConstructible => "not-constructible",
            Self::AbstractInstantiation => "abstract-instantiation",
            Self::UnboundMethod => "unbound-method",
            Self::CertifiedDynamicEscape => "certified-dynamic-escape",
            Self::CertifiedGradualDowncast => "certified-gradual-downcast",
            Self::CertifiedImpureCoercion => "certified-impure-coercion",
            Self::CertifiedVarianceViolation => "certified-variance-violation",
            Self::CertifiedOobAccess => "certified-oob-access",
            Self::CertifiedClassInvariant => "certified-class-invariant",
            Self::CannotInferType => "cannot-infer-type",
        }
    }

    pub const fn is_warning(self) -> bool {
        matches!(
            self,
            Self::FloatingPromise
                | Self::MisusedPromise
                | Self::ImpossibleComparison
                | Self::MayThrow
                | Self::JsDocPrivateAccess
                | Self::CannotInferType
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TypeDiagnostic {
    pub code: TypeDiagCode,
    pub expr: ExprId,
    pub binding: Option<lyze_hir::BindingId>,
    pub message: String,
    pub help: Option<String>,
}
