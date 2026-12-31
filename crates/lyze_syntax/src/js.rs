use oxc_allocator::Allocator;
use oxc_ast::ast::Program;
use oxc_diagnostics::OxcDiagnostic;
use oxc_parser::Parser;
use oxc_span::SourceType;

use crate::span::{DiagnosticLabel, SyntaxDiagnostic, TextSpan};

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum JsParseMode {
    Script,
    Module,
    Unambiguous,
    JsxScript,
    JsxModule,
    Dts,
}

impl JsParseMode {
    fn to_source_type(self) -> SourceType {
        match self {
            Self::Script => SourceType::script(),
            Self::Module => SourceType::mjs(),
            Self::Unambiguous => SourceType::unambiguous(),
            Self::JsxScript => SourceType::script().with_jsx(true),
            Self::JsxModule => SourceType::jsx(),
            Self::Dts => SourceType::d_ts(),
        }
    }
}

pub fn parse_js_with<R>(
    source: &str,
    mode: JsParseMode,
    f: impl FnOnce(&Program<'_>, &[SyntaxDiagnostic]) -> R,
) -> R {
    parse_js_with_parse_flag(source, mode, |program, diags, _| f(program, diags))
}

pub fn parse_js_with_parse_flag<R>(
    source: &str,
    mode: JsParseMode,
    f: impl FnOnce(&Program<'_>, &[SyntaxDiagnostic], bool) -> R,
) -> R {
    let allocator = Allocator::default();
    let ret = Parser::new(&allocator, source, mode.to_source_type()).parse();
    let mut diagnostics: Vec<SyntaxDiagnostic> =
        ret.diagnostics.iter().map(convert_oxc_diagnostic).collect();
    let has_parse_errors = !diagnostics.is_empty();
    if mode != JsParseMode::Dts && !has_parse_errors {
        let is_module = matches!(mode, JsParseMode::Module | JsParseMode::JsxModule)
            || ret.program.source_type.is_module();
        diagnostics.extend(crate::early_errors::check_early_errors(
            &ret.program,
            is_module,
        ));
    }
    f(&ret.program, &diagnostics, has_parse_errors)
}

pub fn parse_js_diagnostics(source: &str, mode: JsParseMode) -> Vec<SyntaxDiagnostic> {
    parse_js_with(source, mode, |_, diags| diags.to_vec())
}

fn convert_oxc_diagnostic(diag: &OxcDiagnostic) -> SyntaxDiagnostic {
    let labels: Vec<DiagnosticLabel> = diag
        .labels
        .iter()
        .map(|label| DiagnosticLabel {
            span: TextSpan::new(label.offset(), label.offset().saturating_add(label.len())),
            message: label.label().map(str::to_owned),
        })
        .collect();

    let primary_span = diag
        .labels
        .iter()
        .find(|l| l.primary())
        .or_else(|| diag.labels.first())
        .map(|l| TextSpan::new(l.offset(), l.offset().saturating_add(l.len())))
        .unwrap_or_default();

    SyntaxDiagnostic {
        message: diag.message.as_ref().to_owned(),
        span: primary_span,
        help: diag.help.as_deref().map(str::to_owned),
        labels,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_esm_parses_cleanly() {
        let src = "import { foo } from './foo.js';\nexport const answer = foo(42);\n";
        let stmt_count = parse_js_with(src, JsParseMode::Module, |program, diags| {
            assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
            program.body.len()
        });
        assert_eq!(stmt_count, 2);
    }

    #[test]
    fn valid_classic_script_parses_cleanly() {
        let src = "var x = 1; function add(a, b) { return a + b; }";
        let diags = parse_js_diagnostics(src, JsParseMode::Script);
        assert!(diags.is_empty(), "unexpected diagnostics: {diags:?}");
    }

    #[test]
    fn top_level_await_rejected_in_classic_script() {
        let src = "const x = await fetch('/api');";
        assert!(!parse_js_diagnostics(src, JsParseMode::Script).is_empty());
        assert!(parse_js_diagnostics(src, JsParseMode::Module).is_empty());
    }

    #[test]
    fn syntax_error_span_and_offset_by() {
        let src = "const x = ;";
        let diags = parse_js_diagnostics(src, JsParseMode::Module);
        assert!(!diags.is_empty());
        let first = &diags[0];
        assert_eq!(
            &src[first.span.start as usize..first.span.end as usize],
            ";",
            "expected span to point at `;`, got {first:?}"
        );
        let shifted = first.offset_by(100);
        assert_eq!(shifted.span.start, first.span.start + 100);
        assert_eq!(shifted.span.end, first.span.end + 100);
    }

    #[test]
    fn incomplete_mid_keystroke_does_not_panic() {
        for src in ["foo.", "arr.map(x => x.", "const a = {", "function f("] {
            let diags = parse_js_diagnostics(src, JsParseMode::Module);
            assert!(!diags.is_empty(), "expected diagnostic for `{src}`");
        }
    }

    #[test]
    fn jsx_and_dts_modes_work() {
        let jsx = "export function App() { return <div className='hi'>Hello</div>; }";
        assert!(parse_js_diagnostics(jsx, JsParseMode::JsxModule).is_empty());

        let jsx_script = "function App() { return <span />; }";
        assert!(parse_js_diagnostics(jsx_script, JsParseMode::JsxScript).is_empty());

        let dts = "export declare function greet(name: string): string;";
        assert!(parse_js_diagnostics(dts, JsParseMode::Dts).is_empty());
    }

    #[test]
    fn unambiguous_mode_handles_cjs_and_esm() {
        let cjs = "var x = 1; module.exports = x;";
        assert!(parse_js_diagnostics(cjs, JsParseMode::Unambiguous).is_empty());

        let esm = "import { foo } from './foo.js'; export const bar = foo();";
        assert!(parse_js_diagnostics(esm, JsParseMode::Unambiguous).is_empty());
    }
}
