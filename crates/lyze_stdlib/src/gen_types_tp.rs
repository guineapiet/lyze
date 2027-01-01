use crate::gen_types::TypeParamEntry;
use crate::model::{StdlibParam, StdlibType};

pub(crate) fn substitute_return_only_tps(
    params: &[StdlibParam],
    ret: &mut StdlibType,
    type_predicate: &mut Option<(u8, Option<Box<StdlibType>>, bool)>,
    tps: &[TypeParamEntry],
    outer_len: usize,
) {
    for (idx, entry) in tps.iter().enumerate().skip(outer_len) {
        let Some(fb) = entry.fallback.as_ref() else {
            continue;
        };
        let Ok(tp_idx) = u8::try_from(idx) else {
            continue;
        };
        if !params
            .iter()
            .any(|p| stdlib_type_mentions_tp(&p.ty, tp_idx))
        {
            substitute_stdlib_tp(ret, tp_idx, fb);
            if let Some((_, Some(pred), _)) = type_predicate.as_mut() {
                substitute_stdlib_tp(pred, tp_idx, fb);
            }
        }
    }
}

fn stdlib_type_mentions_tp(ty: &StdlibType, target: u8) -> bool {
    match ty {
        StdlibType::TypeParam(idx) => *idx == target,
        StdlibType::Array(inner)
        | StdlibType::Promise(inner)
        | StdlibType::IndexRecord(inner)
        | StdlibType::KeyOf(inner) => stdlib_type_mentions_tp(inner, target),
        StdlibType::Map(k, v) => {
            stdlib_type_mentions_tp(k, target) || stdlib_type_mentions_tp(v, target)
        }
        StdlibType::Set(v) => stdlib_type_mentions_tp(v, target),
        StdlibType::Tuple(items) | StdlibType::Union(items) => {
            items.iter().any(|t| stdlib_type_mentions_tp(t, target))
        }
        StdlibType::NamedArgs(_, args) => args.iter().any(|t| stdlib_type_mentions_tp(t, target)),
        StdlibType::Object(props) => props.iter().any(|p| stdlib_type_mentions_tp(&p.ty, target)),
        StdlibType::CtorObject {
            props,
            call_sigs,
            ctor_sigs,
        } => {
            props.iter().any(|p| stdlib_type_mentions_tp(&p.ty, target))
                || call_sigs.iter().chain(ctor_sigs.iter()).any(|s| {
                    s.params
                        .iter()
                        .any(|p| stdlib_type_mentions_tp(&p.ty, target))
                        || stdlib_type_mentions_tp(&s.ret, target)
                })
        }
        StdlibType::Fn(s) => {
            s.params
                .iter()
                .any(|p| stdlib_type_mentions_tp(&p.ty, target))
                || stdlib_type_mentions_tp(&s.ret, target)
        }
        StdlibType::Overloaded(sigs) => sigs.iter().any(|s| {
            s.params
                .iter()
                .any(|p| stdlib_type_mentions_tp(&p.ty, target))
                || stdlib_type_mentions_tp(&s.ret, target)
        }),
        _ => false,
    }
}

fn substitute_stdlib_tp(ty: &mut StdlibType, target: u8, replacement: &StdlibType) {
    match ty {
        StdlibType::TypeParam(idx) if *idx == target => {
            *ty = replacement.clone();
        }
        StdlibType::Array(inner)
        | StdlibType::Promise(inner)
        | StdlibType::IndexRecord(inner)
        | StdlibType::KeyOf(inner) => substitute_stdlib_tp(inner, target, replacement),
        StdlibType::Map(k, v) => {
            substitute_stdlib_tp(k, target, replacement);
            substitute_stdlib_tp(v, target, replacement);
        }
        StdlibType::Set(v) => substitute_stdlib_tp(v, target, replacement),
        StdlibType::Tuple(items) | StdlibType::Union(items) => {
            for t in items {
                substitute_stdlib_tp(t, target, replacement);
            }
        }
        StdlibType::NamedArgs(_, args) => {
            for t in args {
                substitute_stdlib_tp(t, target, replacement);
            }
        }
        StdlibType::Object(props) => {
            for p in props {
                substitute_stdlib_tp(&mut p.ty, target, replacement);
            }
        }
        StdlibType::CtorObject {
            props,
            call_sigs,
            ctor_sigs,
        } => {
            for p in props {
                substitute_stdlib_tp(&mut p.ty, target, replacement);
            }
            for s in call_sigs.iter_mut().chain(ctor_sigs.iter_mut()) {
                for p in &mut s.params {
                    substitute_stdlib_tp(&mut p.ty, target, replacement);
                }
                substitute_stdlib_tp(&mut s.ret, target, replacement);
            }
        }
        StdlibType::Fn(s) => {
            for p in &mut s.params {
                substitute_stdlib_tp(&mut p.ty, target, replacement);
            }
            substitute_stdlib_tp(&mut s.ret, target, replacement);
        }
        StdlibType::Overloaded(sigs) => {
            for s in sigs {
                for p in &mut s.params {
                    substitute_stdlib_tp(&mut p.ty, target, replacement);
                }
                substitute_stdlib_tp(&mut s.ret, target, replacement);
            }
        }
        _ => {}
    }
}
