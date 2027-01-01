use std::sync::Arc;

use lyze_types::{
    BigIntDomain, Bound, BoundVal, DynamicReason, ExportArena, ExportedNominalDef, ExportedPropTy,
    ExportedTy, FnSig, NanState, NominalKey, NominalOrigin, NumDomain, ParamTy, PropTy,
    PropVisibility, StrDomain, Ty, TypeId, TypeStore, export_ty_with_arena, import_nominal_arena,
    import_ty,
};

fn num_range(lo: f64, hi: f64) -> NumDomain {
    NumDomain::range(
        Bound {
            val: BoundVal::finite(lo),
            inclusive: true,
        },
        Bound {
            val: BoundVal::finite(hi),
            inclusive: true,
        },
        true,
        NanState::Absent,
    )
}

fn build_matrix_types(store: &mut TypeStore) -> Vec<TypeId> {
    let arr_num = store.array(TypeStore::NUMBER);
    let arr_str = store.array(TypeStore::STRING);
    let arr_unk = store.array(TypeStore::UNKNOWN);
    let arr_any = store.array(TypeStore::ANY);
    let lit_0 = store.number_lit(0.0f64.to_bits());
    let lit_1 = store.number_lit(1.0f64.to_bits());
    let lit_42 = store.number_lit(42.0f64.to_bits());
    let lit_a = store.string_lit("a");
    let lit_b = store.string_lit("b");
    let lit_true = store.bool_lit(true);
    let lit_false = store.bool_lit(false);
    let ref_pos = store.refined_number(NumDomain::non_negative_int());
    let ref_neg = store.refined_number(num_range(-100.0, -1.0));
    let ref_str_a = store.refined_string(StrDomain::top().narrow_starts_with("foo", true));
    let ref_str_b = store.refined_string(StrDomain::top().narrow_starts_with("bar", true));
    let ref_bi_pos = store.refined_bigint(BigIntDomain::range(Some(1), None));
    let ref_bi_neg = store.refined_bigint(BigIntDomain::range(None, Some(-1)));
    let u_str_num = store.union([TypeStore::STRING, TypeStore::NUMBER]);
    let u_num_null = store.union([TypeStore::NUMBER, TypeStore::NULL]);
    let u_str_undef = store.union([TypeStore::STRING, TypeStore::UNDEFINED]);
    let tuple_ns = store.intern(Ty::Tuple(vec![TypeStore::NUMBER, TypeStore::STRING]));
    let promise_num = store.promise(TypeStore::NUMBER);
    let set_str = store.intern(Ty::Set(TypeStore::STRING));
    let map_sn = store.intern(Ty::Map(TypeStore::STRING, TypeStore::NUMBER));
    let obj_a = store.object(vec![PropTy {
        name: Box::from("a"),
        ty: TypeStore::NUMBER,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }]);
    let obj_b = store.object(vec![PropTy {
        name: Box::from("b"),
        ty: TypeStore::STRING,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }]);
    let open_empty = store.open_object(Vec::new(), None, None);
    let closed_empty = store.object(Vec::new());
    let fn_n_s = store.function(FnSig::simple(
        vec![ParamTy {
            name: Box::from("x"),
            ty: TypeStore::NUMBER,
            optional: false,
        }],
        None,
        TypeStore::STRING,
    ));

    let base_nom = store.new_module_nominal(100, 0, "BaseErr", None);
    let base_inst = store.object_full(
        vec![PropTy {
            name: Box::from("message"),
            ty: TypeStore::STRING,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        None,
        Some(base_nom),
    );
    store.set_nominal_instance_ty(base_nom, base_inst);

    let sub_nom = store.new_module_nominal(100, 1, "SubErr", Some(base_nom));
    let sub_inst = store.object_full(
        vec![
            PropTy {
                name: Box::from("message"),
                ty: TypeStore::STRING,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
            PropTy {
                name: Box::from("code"),
                ty: TypeStore::NUMBER,
                optional: false,
                readonly: false,
                visibility: PropVisibility::Public,
            },
        ],
        None,
        Some(sub_nom),
    );
    store.set_nominal_instance_ty(sub_nom, sub_inst);

    let mut types = vec![
        TypeStore::NUMBER,
        TypeStore::STRING,
        TypeStore::BOOLEAN,
        TypeStore::BIGINT,
        TypeStore::SYMBOL,
        TypeStore::NULL,
        TypeStore::UNDEFINED,
        TypeStore::VOID,
        TypeStore::NEVER,
        TypeStore::UNKNOWN,
        TypeStore::ANY,
        TypeStore::ERROR,
        TypeStore::DYNAMIC_PARAM,
        TypeStore::DYNAMIC_DTS,
        TypeStore::DYNAMIC_EXTERNAL_URL,
        TypeStore::DYNAMIC_OPEN_PROP,
        TypeStore::DYNAMIC_UNRESOLVED,
        arr_num,
        arr_str,
        arr_unk,
        arr_any,
        lit_0,
        lit_1,
        lit_42,
        lit_a,
        lit_b,
        lit_true,
        lit_false,
        ref_pos,
        ref_neg,
        ref_str_a,
        ref_str_b,
        ref_bi_pos,
        ref_bi_neg,
        u_str_num,
        u_num_null,
        u_str_undef,
        tuple_ns,
        promise_num,
        set_str,
        map_sn,
        obj_a,
        obj_b,
        open_empty,
        closed_empty,
        fn_n_s,
        base_inst,
        sub_inst,
    ];
    for i in 0..8u64 {
        types.push(store.number_lit((i as f64 + 10.0).to_bits()));
        types.push(store.string_lit(format!("s{i}")));
    }
    for i in 0..4u8 {
        types.push(store.intern(Ty::TypeParam(i)));
    }
    types
}

#[test]
fn law1_meet_idempotence_glb_disjoint_and_gradual_array() {
    let mut store = TypeStore::new();
    let types = build_matrix_types(&mut store);
    assert!(types.len() >= 60);

    for &t in &types {
        assert_eq!(
            store.meet(t, t),
            t,
            "meet idempotence failed for {:?}",
            store.get(t)
        );
        if t != TypeStore::ERROR {
            assert_eq!(store.meet(t, TypeStore::UNKNOWN), t);
            assert_eq!(store.meet(TypeStore::UNKNOWN, t), t);
            assert_eq!(store.meet(t, TypeStore::NEVER), TypeStore::NEVER);
            assert_eq!(store.meet(TypeStore::NEVER, t), TypeStore::NEVER);
        }
    }

    assert_eq!(
        store.meet(TypeStore::STRING, TypeStore::NUMBER),
        TypeStore::NEVER
    );
    assert_eq!(
        store.meet(TypeStore::BOOLEAN, TypeStore::STRING),
        TypeStore::NEVER
    );

    let base_nom = store.new_module_nominal(200, 0, "Base", None);
    let base_inst = store.object_full(Vec::new(), None, Some(base_nom));
    store.set_nominal_instance_ty(base_nom, base_inst);
    let sub_nom = store.new_module_nominal(200, 1, "Sub", Some(base_nom));
    let sub_inst = store.object_full(Vec::new(), None, Some(sub_nom));
    store.set_nominal_instance_ty(sub_nom, sub_inst);

    assert_eq!(store.meet(sub_inst, base_inst), sub_inst);
    assert_eq!(store.meet(base_inst, sub_inst), sub_inst);

    let arr_unk = store.array(TypeStore::UNKNOWN);
    let arr_any = store.array(TypeStore::ANY);
    let arr_dyn = store.array(TypeStore::DYNAMIC_OPEN_PROP);
    assert_eq!(store.meet(TypeStore::ANY, arr_unk), arr_any);
    assert_eq!(store.meet(arr_unk, TypeStore::ANY), arr_any);
    assert_eq!(store.meet(TypeStore::DYNAMIC_OPEN_PROP, arr_unk), arr_dyn);
    assert_eq!(store.meet(arr_unk, TypeStore::DYNAMIC_OPEN_PROP), arr_dyn);

    let str_or_num = store.union([TypeStore::STRING, TypeStore::NUMBER]);
    assert_eq!(store.meet(str_or_num, TypeStore::STRING), TypeStore::STRING);
    assert_eq!(store.meet(TypeStore::NUMBER, str_or_num), TypeStore::NUMBER);

    let pos = store.refined_number(num_range(0.0, 10.0));
    let neg = store.refined_number(num_range(-10.0, -1.0));
    assert_eq!(store.meet(pos, neg), TypeStore::NEVER);

    let zero_to_5 = store.refined_number(num_range(0.0, 5.0));
    assert_eq!(store.meet(pos, zero_to_5), zero_to_5);

    let s_foo = store.refined_string(StrDomain::top().narrow_starts_with("foo", true));
    let s_lit = store.string_lit("foobar");
    assert_eq!(store.meet(s_foo, s_lit), s_lit);
    assert_eq!(store.meet(s_lit, s_foo), s_lit);

    let bi_pos = store.refined_bigint(BigIntDomain::range(Some(1), None));
    let bi_neg = store.refined_bigint(BigIntDomain::range(None, Some(-1)));
    assert_eq!(store.meet(bi_pos, bi_neg), TypeStore::NEVER);
}

#[test]
fn law2_resolve_member_and_peek_member_parity() {
    let mut store = TypeStore::new();

    let o1 = store.object(vec![PropTy {
        name: Box::from("kind"),
        ty: TypeStore::STRING,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }]);
    let o2 = store.object(vec![PropTy {
        name: Box::from("kind"),
        ty: TypeStore::NUMBER,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }]);
    let u = store.union([o1, o2]);
    let res_u = store.resolve_member(u, "kind");
    let expected_u = store.union([TypeStore::STRING, TypeStore::NUMBER]);
    assert_eq!(res_u.value_ty, Some(expected_u));
    assert!(!res_u.missing_on_closed);
    assert!(!res_u.missing_on_nullish);
    assert!(store.peek_member(u, "kind").is_some());

    let u_null = store.union([o1, TypeStore::NULL]);
    let res_null = store.resolve_member(u_null, "kind");
    assert_eq!(res_null.value_ty, Some(TypeStore::STRING));
    assert!(res_null.missing_on_nullish);

    let tp = store.intern(Ty::TypeParam(0));
    store.set_type_param_bound(0, o1);
    assert_eq!(
        store.resolve_member(tp, "kind").value_ty,
        Some(TypeStore::STRING)
    );
    assert_eq!(store.peek_member(tp, "kind"), Some(TypeStore::STRING));

    let pending_key = NominalKey {
        origin: NominalOrigin::Module {
            file_hash: 777,
            def_idx: 0,
        },
        name: Box::from("PendingBox"),
    };
    let pending_def = Arc::new(ExportedNominalDef {
        key: pending_key.clone(),
        parent: None,
        properties: vec![ExportedPropTy {
            name: Box::from("value"),
            ty: ExportedTy::Number,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        string_index: None,
        number_index: None,
        open: false,
        strict_closed: false,
        init_fields: Vec::new(),
        param_truthy_non_null_fields: Vec::new(),
        super_type_args: Vec::new(),
        alias_ty: None,
        abstract_methods: Vec::new(),
        explicit_void_methods: Vec::new(),
    });
    import_nominal_arena(&mut store, &[pending_def]);
    let nom = store.nominal_by_key(&pending_key).expect("pending nominal");
    let placeholder = store.nominal_instance_ty(nom).expect("placeholder");

    assert!(store.peek_member(placeholder, "value").is_some());
    assert!(store.peek_member(placeholder, "nope").is_none());
    let resolved = store.resolve_member(placeholder, "value");
    assert_eq!(resolved.value_ty, Some(TypeStore::NUMBER));
    assert!(!resolved.missing_on_closed);
}

#[test]
fn law3_hydration_invariant_assignability_and_iterable() {
    let mut store = TypeStore::new();
    let base_nom = store.new_module_nominal(300, 0, "BaseIter", None);
    let base_key = store.nominal_key(base_nom).clone();
    let next_ret = store.object(vec![
        PropTy {
            name: Box::from("value"),
            ty: TypeStore::STRING,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        },
        PropTy {
            name: Box::from("done"),
            ty: TypeStore::BOOLEAN,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        },
    ]);
    let next_fn = store.function(FnSig::simple(Vec::new(), None, next_ret));
    let iter_obj = store.object(vec![PropTy {
        name: Box::from("next"),
        ty: next_fn,
        optional: false,
        readonly: false,
        visibility: PropVisibility::Public,
    }]);
    let iter_fn = store.function(FnSig::simple(Vec::new(), None, iter_obj));
    let mut arena = ExportArena::default();
    let exp_iter = export_ty_with_arena(&store, iter_fn, &mut arena);

    let def = Arc::new(ExportedNominalDef {
        key: base_key.clone(),
        parent: None,
        properties: vec![ExportedPropTy {
            name: Box::from("[Symbol.iterator]"),
            ty: exp_iter,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        string_index: None,
        number_index: None,
        open: false,
        strict_closed: false,
        init_fields: Vec::new(),
        param_truthy_non_null_fields: Vec::new(),
        super_type_args: Vec::new(),
        alias_ty: None,
        abstract_methods: Vec::new(),
        explicit_void_methods: Vec::new(),
    });
    let mut fresh = TypeStore::new();
    import_nominal_arena(&mut fresh, &[def]);
    let nom = fresh.nominal_by_key(&base_key).expect("nom");
    let inst = fresh.nominal_instance_ty(nom).expect("inst");
    assert_eq!(fresh.iterable_elem_ty(inst), Some(TypeStore::STRING));

    let pair_nom = fresh.new_stdlib_nominal("ReadableWritablePair", None);
    let pair_ty = fresh.object_full(Vec::new(), None, Some(pair_nom));
    let ts_nom = fresh.new_stdlib_nominal("TransformStream", None);
    let ts_ty = fresh.object_full(Vec::new(), None, Some(ts_nom));
    assert!(
        fresh.is_assignable(ts_ty, pair_ty),
        "TransformStream should be assignable to ReadableWritablePair"
    );
}

#[test]
fn law4_sig_has_type_param_and_substitute_fn_sig_completeness() {
    let mut store = TypeStore::new();
    let t0 = store.intern(Ty::TypeParam(0));
    let t1 = store.intern(Ty::TypeParam(1));

    let pred_only_sig = FnSig {
        params: vec![ParamTy {
            name: Box::from("x"),
            ty: TypeStore::UNKNOWN,
            optional: false,
        }],
        rest_param: None,
        ret: TypeStore::VOID,
        throws: Vec::new(),
        ambient_throws: Vec::new(),
        rejects: Vec::new(),
        summary: None,
        arity: lyze_types::ArityMode::Declared,
        call_kind: lyze_types::FnCallKind::Function,
        this_ty: None,
        returns_this: false,
        type_predicate: Some((0, Some(t0), true)),
        tp_base: 0,
        tp_count: 0,
    };
    assert!(store.sig_has_type_param(&pred_only_sig));
    let sub_pred = store.substitute_fn_sig(&pred_only_sig, &[Some(TypeStore::STRING)]);
    assert_eq!(
        sub_pred.type_predicate,
        Some((0, Some(TypeStore::STRING), true))
    );

    let this_only_sig = FnSig {
        params: Vec::new(),
        rest_param: None,
        ret: TypeStore::VOID,
        throws: Vec::new(),
        ambient_throws: Vec::new(),
        rejects: Vec::new(),
        summary: None,
        arity: lyze_types::ArityMode::Declared,
        call_kind: lyze_types::FnCallKind::Function,
        this_ty: Some(t1),
        returns_this: false,
        type_predicate: None,
        tp_base: 0,
        tp_count: 0,
    };
    assert!(store.sig_has_type_param(&this_only_sig));
    let sub_this = store.substitute_fn_sig(&this_only_sig, &[None, Some(TypeStore::NUMBER)]);
    assert_eq!(sub_this.this_ty, Some(TypeStore::NUMBER));
}

#[test]
fn law5_export_import_round_trip_preserves_ancestry_and_super_args() {
    let mut store = TypeStore::new();
    let t0 = store.intern(Ty::TypeParam(0));
    let base_nom = store.new_module_nominal(500, 0, "BoxBase", None);
    let base_inst = store.object_full(
        vec![PropTy {
            name: Box::from("item"),
            ty: t0,
            optional: false,
            readonly: false,
            visibility: PropVisibility::Public,
        }],
        None,
        Some(base_nom),
    );
    store.set_nominal_instance_ty(base_nom, base_inst);

    let sub_nom = store.new_module_nominal(500, 1, "StrBox", Some(base_nom));
    let sub_inst = store.object_full(Vec::new(), None, Some(sub_nom));
    store.set_nominal_instance_ty(sub_nom, sub_inst);
    store.set_nominal_super_type_args(sub_nom, vec![Some(TypeStore::STRING)]);

    let mut arena = ExportArena::default();
    let exported = export_ty_with_arena(&store, sub_inst, &mut arena);

    let mut dst = TypeStore::new();
    import_nominal_arena(&mut dst, &arena.nominals);
    let imported = import_ty(&mut dst, &exported);

    let sub_key = store.nominal_key(sub_nom).clone();
    let base_key = store.nominal_key(base_nom).clone();
    let d_sub = dst.nominal_by_key(&sub_key).expect("d_sub");
    let d_base = dst.nominal_by_key(&base_key).expect("d_base");
    assert!(dst.is_nominal_subtype(d_sub, d_base));
    assert_eq!(
        dst.nominal_super_type_args(d_sub),
        Some(&[Some(TypeStore::STRING)][..])
    );
    let res = dst.resolve_member(imported, "item");
    assert_eq!(res.value_ty, Some(TypeStore::STRING));
}

#[test]
fn law6_early_cutoff_whitespace_invariance() {
    let mut store_a = TypeStore::new();
    let mut store_b = TypeStore::new();
    let make_sig = |s: &mut TypeStore| {
        s.function(FnSig::simple(
            vec![ParamTy {
                name: Box::from("x"),
                ty: TypeStore::NUMBER,
                optional: false,
            }],
            None,
            TypeStore::STRING,
        ))
    };
    let mut arena_a = ExportArena::default();
    let mut arena_b = ExportArena::default();
    let fa = make_sig(&mut store_a);
    let fb = make_sig(&mut store_b);
    let ea = export_ty_with_arena(&store_a, fa, &mut arena_a);
    let eb = export_ty_with_arena(&store_b, fb, &mut arena_b);
    assert_eq!(ea, eb);
    assert_eq!(arena_a.nominals, arena_b.nominals);
    assert_eq!(
        ExportedTy::Dynamic(DynamicReason::OpenProperty),
        ExportedTy::Dynamic(DynamicReason::OpenProperty)
    );
}

#[test]
fn law7_slice_v1_soundness_regressions() {
    use lyze_syntax::CanonF64;
    use lyze_types::{BddArena, GuardAtom, GuardId, SymId, ZeroSign};

    let mut store = TypeStore::new();
    let neg_zero = store.number_lit(CanonF64::NEG_ZERO_BITS);
    let pos_zero = store.number_lit(CanonF64::POS_ZERO_BITS);
    assert_ne!(neg_zero, pos_zero);
    assert!(store.is_assignable(neg_zero, TypeStore::NUMBER));
    assert!(!store.is_assignable(neg_zero, pos_zero));
    assert!(!store.is_assignable(pos_zero, neg_zero));
    assert_eq!(
        CanonF64::from_wire_bits(0xfff8_0000_0000_0042).bits(),
        CanonF64::CANON_NAN_BITS
    );
    assert_eq!(CanonF64::NEG_ZERO.same_value_zero(), CanonF64::POS_ZERO);

    let both_zero = NumDomain {
        intervals: vec![lyze_types::Interval::singleton(0.0)],
        is_int: true,
        nan: NanState::Absent,
        zero_sign: ZeroSign::Both,
    };
    let both_zero_ty = store.refined_number(both_zero);
    assert!(matches!(store.get(both_zero_ty), Ty::RefinedNumber(_)));
    assert!(!store.is_assignable(both_zero_ty, pos_zero));

    let falsy_bi = store.keep_falsy(TypeStore::BIGINT);
    assert_eq!(
        store
            .as_bigint_domain(falsy_bi)
            .and_then(|d| d.singleton_value()),
        Some(0)
    );
    let tp0 = store.intern(Ty::TypeParam(0));
    assert_ne!(store.keep_falsy(tp0), TypeStore::NEVER);
    let tp1 = store.intern(Ty::TypeParam(1));
    assert!(!store.is_assignable(TypeStore::STRING, tp1));
    assert!(!store.is_assignable(tp1, TypeStore::NUMBER));

    let mut arr_s = TypeStore::STRING;
    let mut arr_n = TypeStore::NUMBER;
    for _ in 0..20 {
        arr_s = store.array(arr_s);
        arr_n = store.array(arr_n);
    }
    assert!(!store.is_assignable(arr_s, arr_n));

    let huge = NumDomain::singleton(1e308);
    let sum_huge = huge.add(&huge);
    assert!(!sum_huge.is_bottom());
    assert!(!sum_huge.is_int);
    assert!(sum_huge.has_pos_inf());
    let big_mul = NumDomain::singleton(1e200);
    let prod_big = big_mul.mul(&big_mul);
    assert!(!prod_big.is_bottom());
    assert!(!prod_big.is_int);
    let one_div_neg_zero = NumDomain::singleton(1.0).div(&NumDomain::singleton(-0.0));
    assert_eq!(one_div_neg_zero.intervals.len(), 1);
    assert!(matches!(
        one_div_neg_zero.intervals[0].lo.val,
        BoundVal::NegInf
    ));
    assert!(matches!(
        one_div_neg_zero.intervals[0].hi.val,
        BoundVal::NegInf
    ));
    assert!(one_div_neg_zero.intervals[0].lo.inclusive);
    assert!(one_div_neg_zero.intervals[0].hi.inclusive);
    let one_pow_inf = NumDomain::singleton(1.0).pow(&NumDomain::pos_inf());
    assert!(one_pow_inf.is_pure_nan());
    let neg_one_pow_inf = NumDomain::singleton(-1.0).pow(&NumDomain::pos_inf());
    assert!(neg_one_pow_inf.is_pure_nan());
    let neg_base_frac_exp = NumDomain::closed(-2.0, 2.0, false, NanState::Absent)
        .pow(&NumDomain::closed(0.5, 1.5, false, NanState::Absent));
    assert_eq!(neg_base_frac_exp.nan, NanState::Explicit);

    let shl_pos = BigIntDomain::singleton(1).shl(&BigIntDomain::singleton(127));
    assert!(!shl_pos.contains(-1) && !shl_pos.contains(0));
    let shl_neg = BigIntDomain::singleton(-1).shl(&BigIntDomain::singleton(127));
    assert!(!shl_neg.contains(1) && !shl_neg.contains(0));

    let mut bdd = BddArena::new();
    let mut cur = GuardId::TRUE;
    for i in 0..200u16 {
        let a = bdd.atom(GuardAtom::Truthy(SymId(i)));
        cur = bdd.and(cur, a);
    }
    assert_eq!(cur, GuardId::UNKNOWN);
    assert_eq!(bdd.not(cur), GuardId::UNKNOWN);

    let types = build_matrix_types(&mut store);
    for (i, &a) in types.iter().enumerate() {
        for &b in &types[i..] {
            let mab = store.meet(a, b);
            let mba = store.meet(b, a);
            if a != TypeStore::ERROR && b != TypeStore::ERROR && mab != TypeStore::NEVER {
                assert!(
                    store.is_assignable(mab, mba) && store.is_assignable(mba, mab),
                    "meet commutativity failed for ({:?}, {:?}): {:?} vs {:?}",
                    store.get(a),
                    store.get(b),
                    store.get(mab),
                    store.get(mba)
                );
            }
        }
    }
}
