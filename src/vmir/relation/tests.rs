use super::*;
use crate::vmir::{AnalysisError, Domain, FunctionBody, Val, analyze};
use lasso::Rodeo;
use typed_index_collections::TiVec;

/// A hand-built program over one domain sort `T` (member 0).
struct Builder {
    interner: Rodeo,
    decls: Vec<Declaration>,
}

impl Builder {
    fn new() -> Self {
        let mut interner = Rodeo::new();
        let name = interner.get_or_intern("T");
        Builder {
            interner,
            decls: vec![Declaration::Domain(Domain {
                name,
                ty_params: 0.into(),
            })],
        }
    }

    fn sort(&self) -> Type {
        Type::domain(MemberId(0))
    }

    fn push(&mut self, decl: Declaration) -> MemberId {
        self.decls.push(decl);
        MemberId(self.decls.len() - 1)
    }

    fn func(&mut self, name: &str, params: Vec<Type>, ret: Type) -> MemberId {
        let name = self.interner.get_or_intern(name);
        self.push(Declaration::Function(Function {
            name,
            ty_params: 0.into(),
            params: params.into(),
            ret,
            body: None,
            requires: None,
            ensures: None,
            unique: false,
            relation: None,
            extremum: None,
        }))
    }

    /// An abstract `(T, T) -> Bool` with the given derive.
    fn rel(&mut self, name: &str, props: Option<RelationProps>) -> MemberId {
        let t = self.sort();
        let id = self.func(name, vec![t.clone(), t], Type::Bool);
        self.edit(id, |f| f.relation = props);
        id
    }

    /// A nullary `T` constant that is an extremum of some relation.
    fn ext(&mut self, name: &str, ext: Extremum, unique: bool) -> MemberId {
        let t = self.sort();
        let id = self.func(name, vec![], t);
        self.edit(id, |f| {
            f.extremum = Some(ext);
            f.unique = unique;
        });
        id
    }

    fn rule(&mut self, name: &str, vars: usize, premises: Vec<Premise>, conclusion: RelLit) {
        let name = Some(self.interner.get_or_intern(name));
        let vars = vec![self.sort(); vars];
        self.push(Declaration::Rule(Rule {
            name,
            vars,
            premises,
            conclusion,
        }));
    }

    fn edit(&mut self, id: MemberId, f: impl FnOnce(&mut Function)) {
        let Declaration::Function(func) = &mut self.decls[id.0] else {
            panic!("not a function");
        };
        f(func);
    }

    fn build(self) -> Program {
        Program {
            decls: TiVec::from(self.decls),
            interner: self.interner,
            groups: Rodeo::new(),
        }
    }
}

fn lit(rel: MemberId, a: Arg, b: Arg, pos: bool) -> RelLit {
    RelLit {
        rel,
        args: [a, b],
        pos,
    }
}

fn v(i: u8) -> Arg {
    Arg::Var(i)
}

const PARTIAL_ORDER: RelationProps = RelationProps {
    reflexive: true,
    irreflexive: false,
    symmetric: false,
    antisymmetric: true,
    transitive: true,
    total: false,
};

const PREORDER: RelationProps = RelationProps {
    antisymmetric: false,
    ..PARTIAL_ORDER
};

/// The Nagini subtype declarations from `plans/relations.md`.
fn nagini(guard_exclusion: bool) -> Program {
    let mut b = Builder::new();
    let sub = b.rel("issubtype", Some(PARTIAL_ORDER));
    let ext = b.rel("extends_", None);
    let not = b.rel("isnotsubtype", None);
    let object = b.ext("object", Extremum::Top(sub), true);
    b.rule(
        "extends_implies_subtype",
        2,
        vec![Premise::Rel(lit(ext, v(0), v(1), true))],
        lit(sub, v(0), v(1), true),
    );
    let mut exclusion = vec![
        Premise::Rel(lit(ext, v(0), v(2), true)),
        Premise::Rel(lit(ext, v(1), v(2), true)),
    ];
    if guard_exclusion {
        exclusion.push(Premise::Ne(v(0), v(1)));
    }
    b.rule("exclusion", 3, exclusion, lit(not, v(0), v(1), true));
    b.rule(
        "exclusion_propagation",
        3,
        vec![
            Premise::Rel(lit(sub, v(0), v(1), true)),
            Premise::Rel(lit(not, v(1), v(2), true)),
        ],
        lit(sub, v(0), v(2), false),
    );
    b.rule(
        "not_subtype",
        2,
        vec![Premise::Rel(lit(not, v(0), v(1), true))],
        lit(sub, v(0), v(1), false),
    );
    // A ground fact that makes the unguarded exclusion bite: everything
    // directly extends `object`, `object` included.
    b.rule(
        "extends_object",
        1,
        vec![],
        lit(ext, v(0), Arg::Const(object), true),
    );
    b.build()
}

fn malformed(p: &Program) -> String {
    match check_relations(p, true) {
        Err(RelationError::Malformed { member, reason }) => format!("{member}: {reason}"),
        other => panic!("expected a malformed declaration, got {other:?}"),
    }
}

#[test]
fn display_round() {
    let p = nagini(true);
    let text = p.to_string();
    for expected in [
        "#[derive(Reflexive, Antisymmetric, Transitive)]\nfunction issubtype(e0: T, e1: T) -> Bool",
        "#[top(issubtype)]\nunique function object() -> T",
        "rule exclusion: forall e0: T, e1: T, e2: T :: extends_(e0, e2) && extends_(e1, e2) && e0 != e1 ==> isnotsubtype(e0, e1)",
        "rule exclusion_propagation: forall e0: T, e1: T, e2: T :: issubtype(e0, e1) && isnotsubtype(e1, e2) ==> !issubtype(e0, e2)",
        "rule extends_object: forall e0: T :: extends_(e0, object())",
    ] {
        assert!(text.contains(expected), "missing {expected:?} in\n{text}");
    }
    // A relation without properties prints as a plain function.
    assert!(text.contains("\nfunction extends_(e0: T, e1: T) -> Bool"));
}

#[test]
fn nagini_is_consistent() {
    assert_eq!(check_relations(&nagini(true), true), Ok(()));
}

/// Without `a != b`, sibling exclusion derives `isnotsubtype(object, object)`,
/// which contradicts reflexivity: the declarations alone are unsat.
#[test]
fn unguarded_exclusion_is_inconsistent() {
    assert_eq!(
        check_relations(&nagini(false), true),
        Err(RelationError::Inconsistent { sort: "T".into() })
    );
}

/// The consistency check is opt-in: by default inconsistent declarations are
/// accepted like any other assumption, and only the fragment is checked.
#[test]
fn consistency_is_opt_in() {
    assert_eq!(check_relations(&nagini(false), false), Ok(()));
    let analyzed = analyze(nagini(false));
    if std::env::var_os("SILVER_OXIDE_CHECK_RELATIONS").is_none() {
        assert!(analyzed.is_ok());
    } else {
        let err = analyzed.expect_err("inconsistent declarations");
        assert!(matches!(err, AnalysisError::Relation(_)));
    }
}

#[test]
fn fragment_is_always_checked() {
    let mut b = Builder::new();
    b.rel("r", Some(RelationProps::default()));
    assert!(matches!(
        check_relations(&b.build(), false),
        Err(RelationError::Malformed { .. })
    ));
}

#[test]
fn reflexive_and_irreflexive() {
    let mut b = Builder::new();
    b.rel(
        "r",
        Some(RelationProps {
            reflexive: true,
            irreflexive: true,
            ..Default::default()
        }),
    );
    assert!(matches!(
        check_relations(&b.build(), true),
        Err(RelationError::Inconsistent { .. })
    ));
}

/// Flo's `lt`: a strict total order with distinct top and bottom.
#[test]
fn strict_total_order_with_extrema() {
    let mut b = Builder::new();
    let lt = b.rel(
        "lt",
        Some(RelationProps {
            irreflexive: true,
            transitive: true,
            total: true,
            ..Default::default()
        }),
    );
    b.ext("top", Extremum::Top(lt), true);
    b.ext("bottom", Extremum::Bottom(lt), true);
    assert_eq!(check_relations(&b.build(), true), Ok(()));
}

/// Two distinct tops are fine for a preorder (they are equivalent), but not
/// for a partial order.
#[test]
fn two_tops() {
    for (props, ok) in [(PREORDER, true), (PARTIAL_ORDER, false)] {
        let mut b = Builder::new();
        let r = b.rel("r", Some(props));
        b.ext("t1", Extremum::Top(r), true);
        b.ext("t2", Extremum::Top(r), true);
        assert_eq!(check_relations(&b.build(), true).is_ok(), ok, "{props:?}");
    }
}

/// Without `unique`, two tops of a partial order may simply be equal.
#[test]
fn two_non_unique_tops_merge() {
    let mut b = Builder::new();
    let r = b.rel("r", Some(PARTIAL_ORDER));
    b.ext("t1", Extremum::Top(r), false);
    b.ext("t2", Extremum::Top(r), false);
    assert_eq!(check_relations(&b.build(), true), Ok(()));
}

/// A strict order's top and bottom: consistent whether or not they are equal,
/// but `lt(top, bottom)` is not — merged it is `lt(x, x)`, distinct it closes
/// the cycle with `lt(bottom, top)`.
#[test]
fn strict_top_below_bottom() {
    for (unique, top_below_bottom) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut b = Builder::new();
        let lt = b.rel(
            "lt",
            Some(RelationProps {
                irreflexive: true,
                transitive: true,
                ..Default::default()
            }),
        );
        let top = b.ext("top", Extremum::Top(lt), unique);
        let bot = b.ext("bot", Extremum::Bottom(lt), unique);
        if top_below_bottom {
            b.rule(
                "top_below_bottom",
                0,
                vec![],
                lit(lt, Arg::Const(top), Arg::Const(bot), true),
            );
        }
        assert_eq!(
            check_relations(&b.build(), true).is_ok(),
            !top_below_bottom,
            "unique: {unique}, top_below_bottom: {top_below_bottom}"
        );
    }
}

#[test]
fn malformed_relations() {
    let mut b = Builder::new();
    b.rel("r", Some(RelationProps::default()));
    assert_eq!(malformed(&b.build()), "r: empty relation derive");

    let mut b = Builder::new();
    let t = b.sort();
    let r = b.func("r", vec![t.clone(), Type::Int], Type::Bool);
    b.edit(r, |f| f.relation = Some(PREORDER));
    assert_eq!(
        malformed(&b.build()),
        "r: relation r is not of shape (S, S) -> Bool"
    );

    let mut b = Builder::new();
    let r = b.rel("r", Some(PREORDER));
    b.edit(r, |f| {
        f.body = Some(FunctionBody {
            insts: vec![],
            res: Val::Temp(0),
        })
    });
    assert_eq!(malformed(&b.build()), "r: relation r has a body");
}

#[test]
fn malformed_extrema() {
    let mut b = Builder::new();
    let r = b.rel("r", Some(PREORDER));
    let c = b.func("c", vec![], Type::Int);
    b.edit(c, |f| f.extremum = Some(Extremum::Top(r)));
    assert_eq!(malformed(&b.build()), "c: returns Int, but r is over T");

    let mut b = Builder::new();
    let t = b.sort();
    let f = b.func("f", vec![t.clone(), t.clone()], t);
    b.ext("c", Extremum::Bottom(f), false);
    assert_eq!(
        malformed(&b.build()),
        "c: relation f is not of shape (S, S) -> Bool"
    );
}

#[test]
fn malformed_rules() {
    // An unbound binder.
    let mut b = Builder::new();
    let r = b.rel("r", None);
    b.rule("unbound", 1, vec![], lit(r, v(0), v(1), true));
    assert_eq!(malformed(&b.build()), "unbound: e1 is not bound");

    // An unused binder.
    let mut b = Builder::new();
    let r = b.rel("r", None);
    b.rule("unused", 2, vec![], lit(r, v(0), v(0), true));
    assert_eq!(malformed(&b.build()), "unused: binder e1 is unused");

    // A constant that is not an extremum.
    let mut b = Builder::new();
    let r = b.rel("r", None);
    let t = b.sort();
    let c = b.func("c", vec![], t);
    b.rule("const", 1, vec![], lit(r, v(0), Arg::Const(c), true));
    assert_eq!(
        malformed(&b.build()),
        "const: c is not an extremum constant"
    );

    // Two sorts in one rule.
    let mut b = Builder::new();
    let r = b.rel("r", None);
    let s = b.func("s", vec![Type::Int, Type::Int], Type::Bool);
    b.rule(
        "two_sorts",
        2,
        vec![Premise::Rel(lit(s, v(0), v(1), true))],
        lit(r, v(0), v(1), true),
    );
    assert_eq!(
        malformed(&b.build()),
        "two_sorts: s is not over the rule's sort"
    );
}
