//! A shape's family keyed by its graph, up to equivalence (step 2b,
//! `docs/research/macros-one-checker.md`; the user's "Okay", 2026-12-17).
//!
//! A shape is a regular graph: a node per constructor, its children in
//! order, each `mu`'s variable an edge back to the `mu`'s body. The graph
//! is minimized, bisimilar nodes merged (Moore's partition refinement, as
//! an automaton is minimized), and written back out from its root as one
//! shape, a `mu` around each choice a path returns to, and only those (a
//! node of another kind on a path back to it unrolled). Two
//! shapes have one key exactly when their unfoldings, the infinite trees
//! they stand for, are equal: a `mu` and its unrolled form share one, and
//! so do two `mu`s for one cycle. What a shape means is read from its
//! unfolding (an annotation's addresses are relative to where it is in
//! it), so shapes of one key mean the same.
//!
//! A node's label is all of it but its children: an annotation's binding
//! as written, its rib's entries in order; a trailmark by its name, as the
//! library's eliminators tell it. A typed hole, a binding found rather
//! than declared, and a macro's binder are not keyed yet.
//!
//! The FX-26 front end's twin is `macros-graph.fx`, the same text.

use super::{Bind, Delta, Ring, STy};
use fixpt_read::Interner;
use std::rc::Rc;

/// A node's label: all of it but its children.
#[derive(Clone)]
enum Label {
    /// A shape of no children, as it is.
    Leaf(STy),
    Pair,
    Import(Bind),
    Export(Bind),
    Many,
    Union,
}

/// A slot of the graph being built: a node, or a `mu`, which is the node
/// its body is (filled in once its body is built).
enum Slot {
    Node(Label, Vec<usize>),
    Mu(Option<usize>),
}

/// Shape `t`'s key, the text of its canonical shape, and that shape; or why
/// it cannot be keyed yet.
pub(crate) fn key(t: &STy, interner: &Interner) -> Result<(String, STy), String> {
    let nodes = graph(t)?;
    // Moore's refinement: classes first by label and arity, then by the
    // classes of the children in order, until no class splits.
    let labels: Vec<String> = nodes.iter().map(|(l, ks)| Ok(format!("{} {}", label_text(l, interner)?, ks.len()))).collect::<Result<_, String>>()?;
    let mut class = classes(&labels);
    loop {
        let sigs: Vec<String> = nodes.iter().enumerate().map(|(i, (_, ks))| {
            let kids: Vec<String> = ks.iter().map(|k| class[*k].to_string()).collect();
            format!("{} {}", class[i], kids.join(" "))
        }).collect();
        let next = classes(&sigs);
        let done = next.iter().max() == class.iter().max();
        class = next;
        if done {
            break;
        }
    }
    let out = emit(0, &nodes, &class, &mut Vec::new(), &mut Vec::new());
    let canon = to_sty(&out, &mut Vec::new());
    Ok((text(&canon, interner)?, canon))
}

/// Whether each tree of shape `a` is one of shape `b`, and means there what
/// it does in `a` (a family's coercion to another, an identity: the
/// decided N3 lemma, `docs/research/macros-one-checker.md`): a simulation,
/// each choice's members each simulated by one of the other's; a choice
/// only by a choice, so that where an annotation's addresses start (the
/// choice around it) is where it was.
pub(crate) fn includes(a: &STy, b: &STy, interner: &Interner) -> bool {
    let (Ok(x), Ok(y)) = (graph(a), graph(b)) else { return false };
    let label = |l: &Label| label_text(l, interner).ok();
    fn sim(i: usize, j: usize, x: &[(Label, Vec<usize>)], y: &[(Label, Vec<usize>)], label: &dyn Fn(&Label) -> Option<String>, assumed: &[(usize, usize)]) -> bool {
        if assumed.contains(&(i, j)) {
            return true;
        }
        let mut assumed = assumed.to_vec();
        assumed.push((i, j));
        let ((l, ks), (m, js)) = (&x[i], &y[j]);
        match (l, m) {
            (Label::Union, Label::Union) => ks.iter().all(|k| js.iter().any(|j| sim(*k, *j, x, y, label, &assumed))),
            (Label::Union, _) | (_, Label::Union) => false,
            _ => label(l).is_some() && label(l) == label(m) && ks.len() == js.len() && ks.iter().zip(js).all(|(k, j)| sim(*k, *j, x, y, label, &assumed)),
        }
    }
    sim(0, 0, &x, &y, &label, &[])
}

/// Shape `t`'s graph: the nodes reachable from its root, the root first,
/// each its label and its children.
fn graph(t: &STy) -> Result<Vec<(Label, Vec<usize>)>, String> {
    let mut slots = Vec::new();
    let root = build(t, &mut Vec::new(), &mut slots)?;
    // Each slot as the node it is, a `mu` followed to its body.
    let resolve = |mut i: usize| -> Result<usize, String> {
        for _ in 0..=slots.len() {
            match &slots[i] {
                Slot::Node(..) => return Ok(i),
                Slot::Mu(Some(b)) => i = *b,
                Slot::Mu(None) => break,
            }
        }
        Err("a `mu` whose variable is all of it".into())
    };
    // The nodes reachable from the root, numbered in the order found.
    let mut nodes: Vec<(Label, Vec<usize>)> = Vec::new();
    let mut number: Vec<Option<usize>> = vec![None; slots.len()];
    let start = resolve(root)?;
    let mut work = vec![start];
    number[start] = Some(0);
    nodes.push((Label::Pair, Vec::new()));
    while let Some(i) = work.pop() {
        let Slot::Node(label, kids) = &slots[i] else { unreachable!("resolved") };
        let mut ks = Vec::new();
        for &k in kids {
            let k = resolve(k)?;
            let n = match number[k] {
                Some(n) => n,
                None => {
                    number[k] = Some(nodes.len());
                    nodes.push((Label::Pair, Vec::new()));
                    work.push(k);
                    nodes.len() - 1
                }
            };
            ks.push(n);
        }
        nodes[number[i].expect("numbered")] = (label.clone(), ks);
    }
    Ok(nodes)
}

/// Each of `keys` numbered by its first place among them.
fn classes(keys: &[String]) -> Vec<usize> {
    let mut seen: Vec<&String> = Vec::new();
    keys.iter().map(|k| match seen.iter().position(|s| *s == k) {
        Some(n) => n,
        None => {
            seen.push(k);
            seen.len() - 1
        }
    }).collect()
}

/// Shape `t`'s slots, under the `mu`s `env` (the innermost last); its own.
fn build(t: &STy, env: &mut Vec<usize>, slots: &mut Vec<Slot>) -> Result<usize, String> {
    let node = |label: Label, kids: &[&Rc<STy>], env: &mut Vec<usize>, slots: &mut Vec<Slot>| -> Result<usize, String> {
        let at = slots.len();
        slots.push(Slot::Mu(None));
        let ks = kids.iter().map(|k| build(k, env, slots)).collect::<Result<Vec<_>, String>>()?;
        slots[at] = Slot::Node(label, ks);
        Ok(at)
    };
    match t {
        STy::Mu(s, _) => {
            let at = slots.len();
            slots.push(Slot::Mu(None));
            env.push(at);
            let b = build(s, env, slots);
            env.pop();
            slots[at] = Slot::Mu(Some(b?));
            Ok(at)
        }
        STy::Var(k) => env.len().checked_sub(1 + k).map(|i| env[i]).ok_or_else(|| "a `mu`'s variable outside it".into()),
        STy::Pair(a, d) => node(Label::Pair, &[a, d], env, slots),
        STy::Import(s, b) => node(Label::Import(b.clone()), &[s], env, slots),
        STy::Export(s, b) => node(Label::Export(b.clone()), &[s], env, slots),
        STy::Many(s) => node(Label::Many, &[s], env, slots),
        STy::Union(ms) => node(Label::Union, &ms.iter().collect::<Vec<_>>(), env, slots),
        STy::Typed(..) => Err("a family with a typed hole: not yet".into()),
        _ => node(Label::Leaf(t.clone()), &[], env, slots),
    }
}

/// A shape written out from the minimal graph: a node a path returns to
/// is a `mu` (by its class), each return to it a reference.
enum Out {
    Node(Label, Vec<Out>),
    Mu(usize, Box<Out>),
    Ref(usize),
}

/// Class `c`'s shape, `stack` the classes around it, `used` those of them
/// returned to.
fn emit(n: usize, nodes: &[(Label, Vec<usize>)], class: &[usize], stack: &mut Vec<usize>, used: &mut Vec<usize>) -> Out {
    let c = class[n];
    // A return is to a choice where there is one on the way: a `mu` is put
    // only at a choice, so that a member's pairs stay pairs (`(expr . exprs)`
    // is not folded into a `mu` of its own); a cycle of no choice at the
    // node it returns to.
    let choice = |c: usize| nodes.iter().zip(class).any(|((l, _), k)| *k == c && matches!(l, Label::Union));
    if let Some(at) = stack.iter().position(|s| *s == c)
        && (choice(c) || !stack[at..].iter().any(|s| choice(*s)))
    {
        if !used.contains(&c) {
            used.push(c);
        }
        return Out::Ref(c);
    }
    stack.push(c);
    let (label, kids) = &nodes[n];
    let body = Out::Node(label.clone(), kids.iter().map(|k| emit(*k, nodes, class, stack, used)).collect());
    stack.pop();
    // Unrolled, it is on the stack still: a return is to its outer place.
    if stack.contains(&c) {
        return body;
    }
    match used.iter().position(|u| *u == c) {
        Some(at) => {
            used.remove(at);
            Out::Mu(c, Box::new(body))
        }
        None => body,
    }
}

/// Out `o` as a shape, under the `mu`s `mus` (the innermost last).
fn to_sty(o: &Out, mus: &mut Vec<usize>) -> STy {
    match o {
        Out::Mu(c, b) => {
            mus.push(*c);
            let b = to_sty(b, mus);
            mus.pop();
            STy::Mu(Rc::new(b), None)
        }
        Out::Ref(c) => STy::Var(mus.len() - 1 - mus.iter().rposition(|m| m == c).expect("a mu around it")),
        Out::Node(label, kids) => {
            let mut ks = kids.iter().map(|k| Rc::new(to_sty(k, mus)));
            match label {
                Label::Leaf(t) => t.clone(),
                Label::Pair => {
                    let a = ks.next().expect("a car");
                    STy::Pair(a, ks.next().expect("a cdr"))
                }
                Label::Import(b) => STy::Import(ks.next().expect("a part"), b.clone()),
                Label::Export(b) => STy::Export(ks.next().expect("a part"), b.clone()),
                Label::Many => STy::Many(ks.next().expect("a part")),
                Label::Union => STy::Union(ks.collect()),
            }
        }
    }
}

/// A label's text, its binding written.
fn label_text(l: &Label, interner: &Interner) -> Result<String, String> {
    Ok(match l {
        Label::Leaf(t) => super::worlds::sty_text(t, interner),
        Label::Pair => "pair".into(),
        Label::Import(b) => format!("import {}", bind_text(b)?),
        Label::Export(b) => format!("export {}", bind_text(b)?),
        Label::Many => "many".into(),
        Label::Union => "oneof".into(),
    })
}

/// A canonical shape's text, the key: as `sty_text` writes it, with what
/// each annotation binds.
pub(crate) fn text(t: &STy, interner: &Interner) -> Result<String, String> {
    Ok(match t {
        STy::Pair(a, d) => format!("({} . {})", text(a, interner)?, text(d, interner)?),
        STy::Import(s, b) => format!("(import {} {})", text(s, interner)?, bind_text(b)?),
        STy::Export(s, b) => format!("(export {} {})", text(s, interner)?, bind_text(b)?),
        STy::Mu(s, _) => format!("(mu {})", text(s, interner)?),
        STy::Many(s) => format!("(many {})", text(s, interner)?),
        STy::Union(ms) => format!("(oneof {})", ms.iter().map(|m| text(m, interner)).collect::<Result<Vec<_>, String>>()?.join(" ")),
        STy::Typed(..) => return Err("a family with a typed hole: not yet".into()),
        _ => super::worlds::sty_text(t, interner),
    })
}

/// What an annotation binds, as the kernel's signatures write it.
fn bind_text(b: &Bind) -> Result<String, String> {
    Ok(match b {
        Bind::Rib(es) => rib_text(es)?,
        Bind::Cage(rs) => {
            let rs: Vec<String> = rs.iter().map(|r| match r {
                Ring::Rib(es) => rib_text(es),
                Ring::At(a) => Ok(format!("(at {})", addr_text(a))),
                Ring::Shape(a) => Ok(format!("(shape {})", addr_text(a))),
            }).collect::<Result<_, String>>()?;
            format!("(cage{}{})", if rs.is_empty() { "" } else { " " }, rs.join(" "))
        }
        Bind::Shape(a) => format!("(shape {})", addr_text(a)),
        Bind::Direct(_) | Bind::Earlier(_) => return Err("a family whose binding is found, not declared: not yet".into()),
    })
}

fn rib_text(es: &[(super::Addr, Delta)]) -> Result<String, String> {
    let es: Vec<String> = es.iter().map(|(a, d)| {
        let d = match d {
            Delta::None => "none",
            Delta::Var => "var",
            Delta::Dvar => "dvar",
            Delta::Place => "place",
            Delta::Rib => "rib",
            Delta::Env => "env",
            Delta::Syntax(_) => return Err("a family that binds a macro: not yet".to_string()),
        };
        Ok(format!("({} {d})", addr_text(a)))
    }).collect::<Result<_, String>>()?;
    Ok(format!("(rho{}{})", if es.is_empty() { "" } else { " " }, es.join(" ")))
}

/// An address, `A` a car and `D` a cdr, first first; `@` the root.
fn addr_text(a: &[bool]) -> String {
    if a.is_empty() {
        return "@".into();
    }
    a.iter().map(|&x| if x { 'A' } else { 'D' }).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rc(t: STy) -> Rc<STy> {
        Rc::new(t)
    }

    /// `(mu (oneof () (expr . #0)))`, the kernel's `exprs`.
    fn exprs() -> STy {
        STy::Mu(rc(STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Expr), rc(STy::Var(0))))])), None)
    }

    /// A `mu` and its unrolled form share one key, and a list's pairs stay
    /// pairs, a `mu` only at its choice.
    #[test]
    fn a_mu_and_its_unrolling_share_one_key() {
        let i = Interner::default();
        let unrolled = STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Expr), rc(exprs())))]);
        let (a, _) = key(&exprs(), &i).expect("keyed");
        let (b, _) = key(&unrolled, &i).expect("keyed");
        assert_eq!(a, "(mu (oneof () (expr . #0)))");
        assert_eq!(a, b);
        // `(expr . exprs)`, one or more: no `mu` of its own.
        let (c, _) = key(&STy::Pair(rc(STy::Expr), rc(exprs())), &i).expect("keyed");
        assert_eq!(c, "(expr . (mu (oneof () (expr . #0))))");
    }

    /// Two `mu`s for one cycle of two choices share a key with one `mu`.
    #[test]
    fn two_mus_for_one_cycle_share_one_key() {
        let i = Interner::default();
        // (mu (oneof () (expr . (mu (oneof () (bvar . #1))))))
        let two = STy::Mu(rc(STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Expr), rc(STy::Mu(rc(STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Bvar), rc(STy::Var(1))))])), None))))])), None);
        // (mu (oneof () (expr . (oneof () (bvar . #0)))))
        let one = STy::Mu(rc(STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Expr), rc(STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Bvar), rc(STy::Var(0))))]))))])), None);
        assert_eq!(key(&two, &i).expect("keyed").0, key(&one, &i).expect("keyed").0);
        assert_eq!(key(&one, &i).expect("keyed").0, "(mu (oneof () (expr . (oneof () (bvar . #0)))))");
    }

    /// A family of fewer members is included in one of more, a choice only
    /// in a choice; not the other way.
    #[test]
    fn fewer_members_are_included() {
        let i = Interner::default();
        let more = STy::Mu(rc(STy::Union(vec![rc(STy::Nil), rc(STy::Pair(rc(STy::Expr), rc(STy::Var(0)))), rc(STy::Pair(rc(STy::Bvar), rc(STy::Var(0))))])), None);
        assert!(includes(&exprs(), &more, &i));
        assert!(!includes(&more, &exprs(), &i));
        assert!(!includes(&STy::Pair(rc(STy::Expr), rc(exprs())), &exprs(), &i));
    }
}
