use super::*;

#[test]
fn parse_jsdoc_tags_and_typedef() {
    let block = "/**\n * Greets a user.\n * @param {User} user\n * @param {string} [prefix='hi']\n * @returns {string}\n * @deprecated Use greetV2\n */";
    let parsed = parse_jsdoc_block(block).expect("should parse");
    assert_eq!(parsed.info.summary.as_deref(), Some("Greets a user."));
    assert_eq!(parsed.info.params.len(), 2);
    assert_eq!(parsed.info.params[0].name.as_ref(), "user");
    assert!(!parsed.info.params[0].optional);
    assert_eq!(parsed.info.params[1].name.as_ref(), "prefix");
    assert!(parsed.info.params[1].optional);
    assert_eq!(parsed.info.returns, Some(TypeExpr::String));
    assert_eq!(parsed.info.deprecated.as_deref(), Some("Use greetV2"));

    let td = "/**\n * @typedef {Object} User\n * @property {string} name\n * @property {number} [age]\n */";
    let parsed_td = parse_jsdoc_block(td).expect("should parse typedef");
    assert_eq!(parsed_td.typedefs.len(), 1);
    assert_eq!(parsed_td.typedefs[0].name.as_ref(), "User");
    assert!(matches!(
        &parsed_td.typedefs[0].ty,
        TypeExpr::Object { props, .. } if props.len() == 2 && props[1].optional
    ));
}

#[test]
fn parse_type_expr_forms() {
    assert_eq!(parse_type_expr("number"), TypeExpr::Number);
    assert_eq!(
        parse_type_expr("?string"),
        TypeExpr::Union(vec![TypeExpr::String, TypeExpr::Null])
    );
    assert_eq!(
        parse_type_expr("Array.<number>"),
        TypeExpr::Array(Box::new(TypeExpr::Number))
    );
    assert_eq!(
        parse_type_expr("string[]"),
        TypeExpr::Array(Box::new(TypeExpr::String))
    );
    assert_eq!(
        parse_type_expr("keyof User"),
        TypeExpr::KeyOf(Box::new(TypeExpr::Named {
            name: "User".into(),
            args: Vec::new()
        }))
    );
    assert_eq!(
        parse_type_expr("User['name']"),
        TypeExpr::IndexedAccess(
            Box::new(TypeExpr::Named {
                name: "User".into(),
                args: Vec::new()
            }),
            Box::new(TypeExpr::StringLit("name".into()))
        )
    );
    assert_eq!(
        parse_type_expr("T extends string ? number : boolean"),
        TypeExpr::UnsupportedDts
    );
    assert_eq!(
        parse_type_expr("{ [K in keyof T]: T[K] }"),
        TypeExpr::UnsupportedDts
    );
}

#[test]
fn parse_multiline_param_and_rest_param() {
    let block = "/**\n * @param {{\n *   a: number,\n *   b: string\n * }} opts\n * @param {...number} nums\n */";
    let parsed = parse_jsdoc_block(block).expect("should parse");
    assert_eq!(parsed.info.params.len(), 2);
    assert_eq!(parsed.info.params[0].name.as_ref(), "opts");
    assert!(!parsed.info.params[0].is_rest);
    assert!(matches!(
        &parsed.info.params[0].ty,
        Some(TypeExpr::Object { props, .. }) if props.len() == 2
    ));
    assert_eq!(parsed.info.params[1].name.as_ref(), "nums");
    assert!(parsed.info.params[1].is_rest);
    assert_eq!(parsed.info.params[1].ty, Some(TypeExpr::Number));
}

#[test]
fn parse_braceless_type_tag() {
    let single = parse_jsdoc_block("/** @type number[] */").expect("single-line braceless");
    assert_eq!(
        single.info.type_ann,
        Some(TypeExpr::Array(Box::new(TypeExpr::Number)))
    );

    let multi = parse_jsdoc_block("/**\n * @type (string | number)\n */").expect("multi-line");
    assert_eq!(
        multi.info.type_ann,
        Some(TypeExpr::Union(vec![TypeExpr::String, TypeExpr::Number]))
    );

    let malformed = parse_jsdoc_block("/** @type } */");
    assert!(malformed.is_none_or(|p| p.info.type_ann.is_none()));
}
