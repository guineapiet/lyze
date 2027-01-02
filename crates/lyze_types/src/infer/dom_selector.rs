use lyze_hir::HtmlDomElement;

#[derive(Clone, Debug)]
struct CompoundSelector {
    tag: Option<Box<str>>,
    id: Option<Box<str>>,
    classes: Vec<Box<str>>,
    attrs: Vec<(Box<str>, Option<Box<str>>)>,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Combinator {
    Descendant,
    Child,
}

#[derive(Clone, Debug)]
struct ComplexSelector {
    parts: Vec<(Option<Combinator>, CompoundSelector)>,
}

fn parse_selector_list(input: &str) -> Option<Vec<ComplexSelector>> {
    let mut list = Vec::new();
    for raw in input.split(',') {
        let s = raw.trim();
        if s.is_empty() {
            return None;
        }
        list.push(parse_complex_selector(s)?);
    }
    (!list.is_empty()).then_some(list)
}

fn parse_complex_selector(input: &str) -> Option<ComplexSelector> {
    let mut parts = Vec::new();
    let bytes = input.as_bytes();
    let mut i = 0;
    let mut pending_comb: Option<Combinator> = None;
    while i < bytes.len() {
        while i < bytes.len() && bytes[i].is_ascii_whitespace() {
            i += 1;
            if pending_comb.is_none() && !parts.is_empty() {
                pending_comb = Some(Combinator::Descendant);
            }
        }
        if i >= bytes.len() {
            break;
        }
        if bytes[i] == b'>' {
            if parts.is_empty() {
                return None;
            }
            pending_comb = Some(Combinator::Child);
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                i += 1;
            }
            if i >= bytes.len() {
                return None;
            }
        } else if matches!(bytes[i], b'+' | b'~' | b'*' | b':') {
            return None;
        }
        let (compound, next_i) = parse_compound_selector(input, i)?;
        if next_i == i {
            return None;
        }
        parts.push((pending_comb.take(), compound));
        i = next_i;
    }
    (!parts.is_empty()).then_some(ComplexSelector { parts })
}

fn parse_compound_selector(input: &str, start: usize) -> Option<(CompoundSelector, usize)> {
    let bytes = input.as_bytes();
    let mut i = start;
    let mut tag = None;
    let mut id = None;
    let mut classes = Vec::new();
    let mut attrs = Vec::new();

    if i < bytes.len() && (bytes[i].is_ascii_alphabetic() || bytes[i] == b'_') {
        let s = i;
        while i < bytes.len()
            && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'-' | b'_'))
        {
            i += 1;
        }
        tag = Some(input[s..i].to_ascii_lowercase().into_boxed_str());
    }

    while i < bytes.len() {
        match bytes[i] {
            b'#' => {
                i += 1;
                let s = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'-' | b'_'))
                {
                    i += 1;
                }
                if i == s {
                    return None;
                }
                id = Some(input[s..i].to_owned().into_boxed_str());
            }
            b'.' => {
                i += 1;
                let s = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'-' | b'_'))
                {
                    i += 1;
                }
                if i == s {
                    return None;
                }
                classes.push(input[s..i].to_owned().into_boxed_str());
            }
            b'[' => {
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                let ns = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'-' | b'_'))
                {
                    i += 1;
                }
                if i == ns {
                    return None;
                }
                let attr_name = input[ns..i].to_ascii_lowercase().into_boxed_str();
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                let attr_val = if i < bytes.len() && bytes[i] == b'=' {
                    i += 1;
                    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                        i += 1;
                    }
                    if i < bytes.len() && matches!(bytes[i], b'"' | b'\'') {
                        let q = bytes[i];
                        i += 1;
                        let vs = i;
                        while i < bytes.len() && bytes[i] != q {
                            i += 1;
                        }
                        if i >= bytes.len() {
                            return None;
                        }
                        let v = input[vs..i].to_owned().into_boxed_str();
                        i += 1;
                        Some(v)
                    } else {
                        let vs = i;
                        while i < bytes.len() && !bytes[i].is_ascii_whitespace() && bytes[i] != b']'
                        {
                            i += 1;
                        }
                        if i == vs {
                            return None;
                        }
                        Some(input[vs..i].to_owned().into_boxed_str())
                    }
                } else {
                    None
                };
                while i < bytes.len() && bytes[i].is_ascii_whitespace() {
                    i += 1;
                }
                if i >= bytes.len() || bytes[i] != b']' {
                    return None;
                }
                i += 1;
                attrs.push((attr_name, attr_val));
            }
            b':' | b'*' => return None,
            _ => break,
        }
    }

    if tag.is_none() && id.is_none() && classes.is_empty() && attrs.is_empty() {
        return None;
    }
    Some((
        CompoundSelector {
            tag,
            id,
            classes,
            attrs,
        },
        i,
    ))
}

fn matches_compound(el: &HtmlDomElement, sel: &CompoundSelector) -> bool {
    if let Some(ref t) = sel.tag
        && el.tag.as_ref() != t.as_ref()
    {
        return false;
    }
    if let Some(ref id) = sel.id
        && el.id.as_deref() != Some(id.as_ref())
    {
        return false;
    }
    for cls in &sel.classes {
        if !el.classes.iter().any(|c| c.as_ref() == cls.as_ref()) {
            return false;
        }
    }
    for (name, val_opt) in &sel.attrs {
        let Some((_, el_val)) = el.attrs.iter().find(|(k, _)| k.as_ref() == name.as_ref()) else {
            return false;
        };
        if let Some(expected) = val_opt
            && el_val.as_deref() != Some(expected.as_ref())
        {
            return false;
        }
    }
    true
}

fn matches_complex(elements: &[HtmlDomElement], el_idx: usize, sel: &ComplexSelector) -> bool {
    let Some((_, last)) = sel.parts.last() else {
        return false;
    };
    if !matches_compound(&elements[el_idx], last) {
        return false;
    }
    let mut cur_idx = el_idx;
    for pi in (0..sel.parts.len() - 1).rev() {
        let comb = sel.parts[pi + 1].0.unwrap_or(Combinator::Descendant);
        let target = &sel.parts[pi].1;
        match comb {
            Combinator::Child => {
                let Some(p) = elements[cur_idx].parent else {
                    return false;
                };
                if !matches_compound(&elements[p as usize], target) {
                    return false;
                }
                cur_idx = p as usize;
            }
            Combinator::Descendant => {
                let mut found = None;
                let mut p_opt = elements[cur_idx].parent;
                while let Some(p) = p_opt {
                    if matches_compound(&elements[p as usize], target) {
                        found = Some(p as usize);
                        break;
                    }
                    p_opt = elements[p as usize].parent;
                }
                let Some(f) = found else {
                    return false;
                };
                cur_idx = f;
            }
        }
    }
    true
}

fn is_strict_descendant(elements: &[HtmlDomElement], el_idx: usize, root_idx: u32) -> bool {
    let mut p_opt = elements[el_idx].parent;
    while let Some(p) = p_opt {
        if p == root_idx {
            return true;
        }
        p_opt = elements[p as usize].parent;
    }
    false
}

pub(crate) fn match_selector_indices(
    elements: &[HtmlDomElement],
    selector: &str,
    visible_only: Option<u32>,
    scope_root: Option<u32>,
) -> Option<Vec<u32>> {
    let list = parse_selector_list(selector)?;
    let mut out = Vec::new();
    for (i, el) in elements.iter().enumerate() {
        if let Some(max_script) = visible_only
            && el.before_script_index > max_script
        {
            continue;
        }
        if let Some(root_idx) = scope_root
            && !is_strict_descendant(elements, i, root_idx)
        {
            continue;
        }
        if list.iter().any(|sel| matches_complex(elements, i, sel)) {
            out.push(i as u32);
        }
    }
    Some(out)
}
