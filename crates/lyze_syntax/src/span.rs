use oxc_span::Span;

#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TextSpan {
    pub start: u32,
    pub end: u32,
}

impl TextSpan {
    #[inline]
    pub const fn new(start: u32, end: u32) -> Self {
        Self { start, end }
    }

    #[inline]
    pub const fn offset_by(self, base: u32) -> Self {
        Self {
            start: self.start.saturating_add(base),
            end: self.end.saturating_add(base),
        }
    }
}

impl From<Span> for TextSpan {
    #[inline]
    fn from(span: Span) -> Self {
        Self::new(span.start, span.end)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DiagnosticLabel {
    pub span: TextSpan,
    pub message: Option<String>,
}

impl DiagnosticLabel {
    pub fn offset_by(&self, base: u32) -> Self {
        Self {
            span: self.span.offset_by(base),
            message: self.message.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SyntaxDiagnostic {
    pub message: String,
    pub span: TextSpan,
    pub help: Option<String>,
    pub labels: Vec<DiagnosticLabel>,
}

impl SyntaxDiagnostic {
    pub fn new(message: impl Into<String>, span: TextSpan) -> Self {
        Self {
            message: message.into(),
            span,
            help: None,
            labels: Vec::new(),
        }
    }

    pub fn offset_by(&self, base: u32) -> Self {
        Self {
            message: self.message.clone(),
            span: self.span.offset_by(base),
            help: self.help.clone(),
            labels: self.labels.iter().map(|l| l.offset_by(base)).collect(),
        }
    }
}
