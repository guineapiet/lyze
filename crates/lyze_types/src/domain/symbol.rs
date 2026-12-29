#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SymbolDomain {
    Unique(u32),
    Registered(Box<str>),
    Any,
}

impl SymbolDomain {
    pub fn is_top(&self) -> bool {
        matches!(self, Self::Any)
    }

    pub fn is_subset(&self, other: &Self) -> bool {
        match (self, other) {
            (_, Self::Any) => true,
            (Self::Unique(a), Self::Unique(b)) => a == b,
            (Self::Registered(a), Self::Registered(b)) => a == b,
            _ => false,
        }
    }

    pub fn is_disjoint(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Any, _) | (_, Self::Any) => false,
            (Self::Unique(a), Self::Unique(b)) => a != b,
            (Self::Registered(a), Self::Registered(b)) => a != b,
            (Self::Unique(_), Self::Registered(_)) | (Self::Registered(_), Self::Unique(_)) => true,
        }
    }

    pub fn display(&self) -> String {
        match self {
            Self::Unique(id) => format!("unique symbol (#{id})"),
            Self::Registered(key) => format!("symbol (for \"{key}\")"),
            Self::Any => "symbol".to_string(),
        }
    }
}
