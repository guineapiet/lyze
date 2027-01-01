use super::{Ty, TypeId, TypeStore};

impl TypeStore {
    pub fn is_disjoint(&self, a: TypeId, b: TypeId) -> bool {
        self.is_disjoint_inner(a, b, 0)
    }

    fn is_disjoint_inner(&self, a: TypeId, b: TypeId, depth: usize) -> bool {
        if depth > 16 {
            return false;
        }
        if a == b {
            return matches!(self.get(a), Ty::Never);
        }
        let ta = self.get(a);
        let tb = self.get(b);

        if matches!(ta, Ty::Never) || matches!(tb, Ty::Never) {
            return true;
        }
        if matches!(
            ta,
            Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown | Ty::TypeParam(_)
        ) || matches!(
            tb,
            Ty::Any | Ty::Dynamic(_) | Ty::Error | Ty::Unknown | Ty::TypeParam(_)
        ) {
            return false;
        }
        if let Ty::Union(ma) = ta {
            return ma.iter().all(|&x| self.is_disjoint_inner(x, b, depth + 1));
        }
        if let Ty::Union(mb) = tb {
            return mb.iter().all(|&y| self.is_disjoint_inner(a, y, depth + 1));
        }

        match (ta, tb) {
            (Ty::NumberLiteral(x), Ty::NumberLiteral(y)) => x != y,
            (Ty::RefinedNumber(x), Ty::RefinedNumber(y)) => x.is_disjoint(y),
            (Ty::RefinedNumber(x), Ty::NumberLiteral(y))
            | (Ty::NumberLiteral(y), Ty::RefinedNumber(x)) => {
                x.is_disjoint(&crate::domain::NumDomain::singleton(f64::from_bits(*y)))
            }
            (Ty::RefinedNumber(_), Ty::Number) | (Ty::Number, Ty::RefinedNumber(_)) => false,
            (Ty::StringLiteral(x), Ty::StringLiteral(y)) => x != y,
            (Ty::RefinedString(x), Ty::RefinedString(y)) => x.is_disjoint(y),
            (Ty::RefinedString(x), Ty::StringLiteral(y))
            | (Ty::StringLiteral(y), Ty::RefinedString(x)) => {
                x.is_disjoint(&crate::domain::StrDomain::from_literal(y))
            }
            (Ty::RefinedString(_), Ty::String) | (Ty::String, Ty::RefinedString(_)) => false,
            (Ty::RefinedBigInt(x), Ty::RefinedBigInt(y)) => x.is_disjoint(y),
            (Ty::RefinedBigInt(_), Ty::BigInt) | (Ty::BigInt, Ty::RefinedBigInt(_)) => false,
            (Ty::RefinedSymbol(x), Ty::RefinedSymbol(y)) => x.is_disjoint(y),
            (Ty::RefinedSymbol(_), Ty::Symbol) | (Ty::Symbol, Ty::RefinedSymbol(_)) => false,
            (Ty::BoolLiteral(x), Ty::BoolLiteral(y)) => x != y,
            (Ty::Number, Ty::NumberLiteral(_))
            | (Ty::NumberLiteral(_), Ty::Number)
            | (Ty::String, Ty::StringLiteral(_))
            | (Ty::StringLiteral(_), Ty::String)
            | (Ty::Boolean, Ty::BoolLiteral(_))
            | (Ty::BoolLiteral(_), Ty::Boolean)
            | (Ty::Undefined, Ty::Void)
            | (Ty::Void, Ty::Undefined) => false,
            (Ty::Object(oa), Ty::Object(ob)) => {
                if let (Some(na), Some(nb)) = (oa.nominal, ob.nominal)
                    && !self.is_nominal_subtype(na, nb)
                    && !self.is_nominal_subtype(nb, na)
                {
                    return true;
                }
                for pa in &oa.properties {
                    if let Some(pb) = ob.properties.iter().find(|p| p.name == pa.name)
                        && !pa.optional
                        && !pb.optional
                        && self.is_disjoint_inner(pa.ty, pb.ty, depth + 1)
                    {
                        return true;
                    }
                }
                false
            }
            (Ty::Array(_), Ty::Tuple(_)) | (Ty::Tuple(_), Ty::Array(_)) => false,
            (Ty::Object(_), Ty::Callable(_)) | (Ty::Callable(_), Ty::Object(_)) => false,
            _ => std::mem::discriminant(ta) != std::mem::discriminant(tb),
        }
    }
}
