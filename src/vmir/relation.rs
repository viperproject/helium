//! Declared binary relations: derive-style properties on abstract functions,
//! extremum constants, and Horn-style rules over them.
//!
//! A **relation symbol** is an ordinary abstract function `R(a: S, b: S): Bool`
//! — non-generic, no body, no contracts, not `unique`. Nothing here changes how
//! it is evaluated: it stays an uninterpreted function, and the declarations
//! below only *add* facts about it. Each construct means exactly one formula:
//!
//! | Construct | Meaning |
//! |---|---|
//! | `Reflexive` | `∀a. R(a,a)` |
//! | `Irreflexive` | `∀a. ¬R(a,a)` |
//! | `Symmetric` | `∀a b. R(a,b) ⟹ R(b,a)` |
//! | `Antisymmetric` | `∀a b. R(a,b) ∧ R(b,a) ⟹ a = b` |
//! | `Transitive` | `∀a b c. R(a,b) ∧ R(b,c) ⟹ R(a,c)` |
//! | `Total` | `∀a b. a ≠ b ⟹ R(a,b) ∨ R(b,a)` |
//! | `top(R)` = t | `∀a. a ≠ t ⟹ R(a,t)` |
//! | `bottom(R)` = s | `∀a. a ≠ s ⟹ R(s,a)` |
//! | rule | `∀vars. premises ⟹ conclusion` |
//!
//! `Total` is stated on distinct elements, so it is connexity for a reflexive
//! relation and trichotomy for an irreflexive one. The extrema are the weakest
//! form: `R(t,t)` comes from `Reflexive` when present, and `¬R(t,a)` follows
//! from antisymmetry or asymmetry, never from `top` alone — so a preorder's top
//! (Gobra) is not forced to be strictly above everything.
//!
//! [`check_relations`] checks the fragment (shapes and types). Like any
//! assumption, the declarations may be inconsistent — that is the writer's
//! business, as with `assume false`. The opt-in `consistency` check (the
//! `SILVER_OXIDE_CHECK_RELATIONS` flag in `vmir::analyze`) additionally
//! verifies that the declarations over each sort have a model.

use crate::vmir::display::VmirDisplay;
use crate::vmir::{Declaration, Function, MemberId, Program, Type};
use lasso::Spur;
use std::fmt::{self, Display, Formatter};

/// The derive-style properties of a relation symbol (see the module table).
/// Stored on the relation's [`Function`]; never all-false (then it is `None`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct RelationProps {
    pub reflexive: bool,
    pub irreflexive: bool,
    pub symmetric: bool,
    pub antisymmetric: bool,
    pub transitive: bool,
    pub total: bool,
}

impl RelationProps {
    /// The set properties by their derive name, in declaration order.
    pub fn names(&self) -> impl Iterator<Item = &'static str> {
        [
            (self.reflexive, "Reflexive"),
            (self.irreflexive, "Irreflexive"),
            (self.symmetric, "Symmetric"),
            (self.antisymmetric, "Antisymmetric"),
            (self.transitive, "Transitive"),
            (self.total, "Total"),
        ]
        .into_iter()
        .filter_map(|(set, name)| set.then_some(name))
    }

    pub fn is_empty(&self) -> bool {
        self.names().next().is_none()
    }
}

/// A nullary abstract function declared the greatest (`Top`) or least
/// (`Bottom`) element of the named relation symbol.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Extremum {
    Top(MemberId),
    Bottom(MemberId),
}

impl Extremum {
    /// The relation symbol this constant is an extremum of.
    pub fn relation(&self) -> MemberId {
        match self {
            Extremum::Top(r) | Extremum::Bottom(r) => *r,
        }
    }
}

/// `∀vars. premises ⟹ conclusion`, all over one sort. The conclusion is one
/// relation literal: the rule says an edge does, or does not, exist.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Rule {
    pub name: Option<Spur>,
    /// The binder types, referred to as [`Arg::Var`] by index.
    pub vars: Vec<Type>,
    pub premises: Vec<Premise>,
    pub conclusion: RelLit,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Premise {
    /// A relation literal, positive or negated.
    Rel(RelLit),
    /// The two arguments are distinct.
    Ne(Arg, Arg),
}

/// `rel(args[0], args[1])` when `pos`, otherwise its negation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RelLit {
    pub rel: MemberId,
    pub args: [Arg; 2],
    pub pos: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arg {
    /// A rule binder, by index into [`Rule::vars`].
    Var(u8),
    /// An extremum constant (a function with [`Function::extremum`] set).
    Const(MemberId),
}

// ---------------------------------------------------------------- display

impl Display for RelationProps {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "#[derive({})]",
            self.names().collect::<Vec<_>>().join(", ")
        )
    }
}

impl Display for VmirDisplay<'_, &'_ Extremum> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.item {
            Extremum::Top(r) => write!(f, "#[top({})]", self.member(*r)),
            Extremum::Bottom(r) => write!(f, "#[bottom({})]", self.member(*r)),
        }
    }
}

impl Display for VmirDisplay<'_, &'_ Arg> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.item {
            Arg::Var(i) => write!(f, "e{i}"),
            Arg::Const(c) => write!(f, "{}()", self.member(*c)),
        }
    }
}

impl Display for VmirDisplay<'_, &'_ RelLit> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let [a, b] = &self.item.args;
        if !self.item.pos {
            write!(f, "!")?;
        }
        write!(
            f,
            "{}({}, {})",
            self.member(self.item.rel),
            self.with(a),
            self.with(b)
        )
    }
}

impl Display for VmirDisplay<'_, &'_ Premise> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.item {
            Premise::Rel(lit) => write!(f, "{}", self.with(lit)),
            Premise::Ne(a, b) => write!(f, "{} != {}", self.with(a), self.with(b)),
        }
    }
}

impl<'a> Display for VmirDisplay<'a, &'a Rule> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let r = self.item;
        write!(f, "rule")?;
        if let Some(n) = &r.name {
            write!(f, " {}", self.interner.resolve(n))?;
        }
        write!(f, ":")?;
        if !r.vars.is_empty() {
            let vars: Vec<_> = r
                .vars
                .iter()
                .enumerate()
                .map(|(i, ty)| format!("e{i}: {}", self.with(ty)))
                .collect();
            write!(f, " forall {} ::", vars.join(", "))?;
        }
        if !r.premises.is_empty() {
            let premises: Vec<_> = r
                .premises
                .iter()
                .map(|p| self.with(p).to_string())
                .collect();
            write!(f, " {} ==>", premises.join(" && "))?;
        }
        write!(f, " {}", self.with(&r.conclusion))
    }
}

// ---------------------------------------------------------------- checks

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RelationError {
    /// A declaration outside the fragment: a property, extremum or rule on the
    /// wrong kind of member, or ill-typed. `member` is the offending
    /// declaration's name.
    Malformed { member: String, reason: String },
    /// The properties, extrema and rules over `sort` have no model, so they
    /// would make every program verify.
    Inconsistent { sort: String },
    /// Too many extremum constants over `sort` for the exhaustive model check.
    TooManyExtrema { sort: String, count: usize },
}

impl Display for RelationError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            Self::Malformed { member, reason } => write!(f, "{member}: {reason}"),
            Self::Inconsistent { sort } => {
                write!(f, "the relation declarations over {sort} are inconsistent")
            }
            Self::TooManyExtrema { sort, count } => write!(
                f,
                "{count} extremum constants over {sort}: more than the consistency check supports ({MAX_EXTREMA})"
            ),
        }
    }
}

/// The consistency check enumerates partitions of the extremum constants
/// (Bell numbers); 8 constants are 4140 partitions.
const MAX_EXTREMA: usize = 8;

/// Check every relation declaration in `program` is in the fragment. With
/// `consistency`, also check that each sort's declarations have a model.
pub fn check_relations(program: &Program, consistency: bool) -> Result<(), RelationError> {
    let mut sorts: Vec<&Type> = Vec::new();
    for (id, decl) in program.decls.iter_enumerated() {
        let malformed = |reason: String| RelationError::Malformed {
            member: display_name(program, id),
            reason,
        };
        let sort = match decl {
            Declaration::Function(f) => {
                if let Some(props) = &f.relation
                    && props.is_empty()
                {
                    return Err(malformed("empty relation derive".into()));
                }
                match (&f.relation, &f.extremum) {
                    (Some(_), Some(_)) => {
                        return Err(malformed("a relation cannot be an extremum".into()));
                    }
                    (Some(_), None) => relation_sort(program, id).map_err(malformed)?,
                    (None, Some(ext)) => extremum_sort(program, f, ext).map_err(malformed)?,
                    (None, None) => continue,
                }
            }
            Declaration::Rule(rule) => rule_sort(program, rule).map_err(malformed)?,
            _ => continue,
        };
        if !sorts.contains(&sort) {
            sorts.push(sort);
        }
    }
    if !consistency {
        return Ok(());
    }
    for sort in sorts {
        if !sort_consistent(program, sort)? {
            return Err(RelationError::Inconsistent {
                sort: program_type(program, sort),
            });
        }
    }
    Ok(())
}

fn display_name(program: &Program, id: MemberId) -> String {
    match &program.decls[id] {
        Declaration::Rule(Rule { name: None, .. }) => format!("rule #{}", id.0),
        _ => program.name(id).to_string(),
    }
}

fn program_type(program: &Program, ty: &Type) -> String {
    VmirDisplay::new(ty, &program.decls, &program.interner, &program.groups).to_string()
}

/// `f` is abstract: no type params, body or contracts.
fn abstract_fn(f: &Function) -> Result<(), String> {
    if f.ty_params.count() != 0 {
        return Err("generic relations are not supported".into());
    }
    if f.body.is_some() {
        return Err("has a body".into());
    }
    if f.requires.is_some() || f.ensures.is_some() {
        return Err("has a contract".into());
    }
    Ok(())
}

/// The sort `S` of the relation symbol `id`: an abstract `(S, S) -> Bool` that
/// is not a constant.
fn relation_sort(program: &Program, id: MemberId) -> Result<&Type, String> {
    let name = program.name(id);
    let Declaration::Function(f) = &program.decls[id] else {
        return Err(format!("{name} is not a function, so not a relation"));
    };
    let shape = || -> Result<&Type, String> {
        abstract_fn(f)?;
        if f.unique || f.extremum.is_some() {
            return Err("is a constant".into());
        }
        let params: Vec<_> = f.params.iter().collect();
        if params.len() != 2 || params[0] != params[1] || f.ret != Type::Bool {
            return Err("is not of shape (S, S) -> Bool".into());
        }
        Ok(params[0])
    };
    shape().map_err(|e| format!("relation {name} {e}"))
}

/// The sort of the extremum constant `f`, which must match its relation's.
fn extremum_sort<'p>(
    program: &'p Program,
    f: &'p Function,
    ext: &Extremum,
) -> Result<&'p Type, String> {
    abstract_fn(f)?;
    if !f.params.is_empty() {
        return Err("an extremum must be nullary".into());
    }
    let sort = relation_sort(program, ext.relation())?;
    if *sort != f.ret {
        return Err(format!(
            "returns {}, but {} is over {}",
            program_type(program, &f.ret),
            program.name(ext.relation()),
            program_type(program, sort)
        ));
    }
    Ok(sort)
}

/// Check `rule` is in the fragment and return its one sort.
fn rule_sort<'p>(program: &'p Program, rule: &Rule) -> Result<&'p Type, String> {
    let sort = relation_sort(program, rule.conclusion.rel)?;
    if rule.vars.len() > usize::from(u8::MAX) + 1 {
        return Err("too many binders".into());
    }
    for (i, ty) in rule.vars.iter().enumerate() {
        if ty != sort {
            return Err(format!(
                "binder e{i} is {}, but the rule is over {}",
                program_type(program, ty),
                program_type(program, sort)
            ));
        }
    }
    let mut used = vec![false; rule.vars.len()];
    let mut arg = |a: &Arg| -> Result<(), String> {
        match *a {
            Arg::Var(i) => match used.get_mut(usize::from(i)) {
                Some(u) => *u = true,
                None => return Err(format!("e{i} is not bound")),
            },
            Arg::Const(c) => {
                let cname = program.name(c);
                let Declaration::Function(cf) = &program.decls[c] else {
                    return Err(format!("{cname} is not a function"));
                };
                if cf.extremum.is_none() {
                    return Err(format!("{cname} is not an extremum constant"));
                }
                if cf.ret != *sort {
                    return Err(format!("{cname} is not over the rule's sort"));
                }
            }
        }
        Ok(())
    };
    let lit = |l: &RelLit, arg: &mut dyn FnMut(&Arg) -> Result<(), String>| {
        if relation_sort(program, l.rel)? != sort {
            return Err(format!(
                "{} is not over the rule's sort",
                program.name(l.rel)
            ));
        }
        l.args.iter().try_for_each(arg)
    };
    lit(&rule.conclusion, &mut arg)?;
    for p in &rule.premises {
        match p {
            Premise::Rel(l) => lit(l, &mut arg)?,
            Premise::Ne(a, b) => {
                arg(a)?;
                arg(b)?;
            }
        }
    }
    if let Some(i) = used.iter().position(|u| !u) {
        return Err(format!("binder e{i} is unused"));
    }
    Ok(sort)
}

// ------------------------------------------------------ consistency check
//
// Every construct is a universal sentence whose only function symbols are the
// extremum constants. A universal sentence holds in every substructure, so if
// the declarations have any model, the substructure generated by the constants
// is one: at most `max(1, #constants)` elements, each the value of some
// constant. Enumerating the partitions of the constants (which ones are equal)
// and solving the ground clauses for each is therefore an exact check.

/// A ground relation cell `rel(i, j)` as a SAT variable, with its polarity.
type Lit = (usize, bool);

/// Whether the declarations over `sort` (already fragment-checked) have a model.
fn sort_consistent(program: &Program, sort: &Type) -> Result<bool, RelationError> {
    // The relation symbols over `sort` that occur anywhere, the extremum
    // constants (with their `unique` flag), and the rules.
    let mut rels: Vec<MemberId> = Vec::new();
    let mut consts: Vec<(MemberId, Extremum, bool)> = Vec::new();
    let mut rules: Vec<&Rule> = Vec::new();
    let note = |r: MemberId, rels: &mut Vec<MemberId>| {
        if !rels.contains(&r) {
            rels.push(r);
        }
    };
    let over_sort = |r: MemberId| match &program.decls[r] {
        Declaration::Function(f) => f.params.iter().next() == Some(sort),
        _ => unreachable!("fragment-checked: {r:?} is a relation"),
    };
    for (id, decl) in program.decls.iter_enumerated() {
        match decl {
            Declaration::Function(f) => {
                if f.relation.is_some() && over_sort(id) {
                    note(id, &mut rels);
                }
                if let Some(ext) = f.extremum
                    && f.ret == *sort
                {
                    note(ext.relation(), &mut rels);
                    consts.push((id, ext, f.unique));
                }
            }
            Declaration::Rule(rule) if over_sort(rule.conclusion.rel) => {
                rules.push(rule);
                note(rule.conclusion.rel, &mut rels);
                for p in &rule.premises {
                    if let Premise::Rel(l) = p {
                        note(l.rel, &mut rels);
                    }
                }
            }
            _ => {}
        }
    }
    if consts.len() > MAX_EXTREMA {
        return Err(RelationError::TooManyExtrema {
            sort: program_type(program, sort),
            count: consts.len(),
        });
    }
    let rel_index = |r: MemberId| rels.iter().position(|&x| x == r).unwrap();
    let const_index = |c: MemberId| consts.iter().position(|k| k.0 == c).unwrap();
    let props = |r: MemberId| match &program.decls[r] {
        Declaration::Function(f) => f.relation.unwrap_or_default(),
        _ => unreachable!("fragment-checked: {r:?} is a relation"),
    };

    let mut found = false;
    for_each_partition(consts.len(), &mut |block: &[usize], blocks: usize| {
        // Two unique constants never share an element.
        for (a, ca) in consts.iter().enumerate() {
            for (b, cb) in consts.iter().enumerate().skip(a + 1) {
                if ca.2 && cb.2 && block[a] == block[b] {
                    return false;
                }
            }
        }
        let n = blocks.max(1);
        let var = |r: usize, i: usize, j: usize| (r * n + i) * n + j;
        let mut clauses: Vec<Vec<Lit>> = Vec::new();
        for (ri, &r) in rels.iter().enumerate() {
            let p = props(r);
            for i in 0..n {
                if p.reflexive {
                    clauses.push(vec![(var(ri, i, i), true)]);
                }
                if p.irreflexive {
                    clauses.push(vec![(var(ri, i, i), false)]);
                }
                for j in 0..n {
                    if p.symmetric {
                        clauses.push(vec![(var(ri, i, j), false), (var(ri, j, i), true)]);
                    }
                    if i != j && p.antisymmetric {
                        clauses.push(vec![(var(ri, i, j), false), (var(ri, j, i), false)]);
                    }
                    if i != j && p.total {
                        clauses.push(vec![(var(ri, i, j), true), (var(ri, j, i), true)]);
                    }
                    if p.transitive {
                        for k in 0..n {
                            clauses.push(vec![
                                (var(ri, i, j), false),
                                (var(ri, j, k), false),
                                (var(ri, i, k), true),
                            ]);
                        }
                    }
                }
            }
        }
        for (c, (_, ext, _)) in consts.iter().enumerate() {
            let (ri, t) = (rel_index(ext.relation()), block[c]);
            for a in (0..n).filter(|&a| a != t) {
                let cell = match ext {
                    Extremum::Top(_) => var(ri, a, t),
                    Extremum::Bottom(_) => var(ri, t, a),
                };
                clauses.push(vec![(cell, true)]);
            }
        }
        for rule in &rules {
            // Every assignment of the binders to elements, odometer-style.
            let mut env = vec![0usize; rule.vars.len()];
            loop {
                let val = |a: &Arg| match *a {
                    Arg::Var(i) => env[usize::from(i)],
                    Arg::Const(c) => block[const_index(c)],
                };
                // A false `≠` premise satisfies the instance outright.
                let blocked = rule
                    .premises
                    .iter()
                    .any(|p| matches!(p, Premise::Ne(a, b) if val(a) == val(b)));
                if !blocked {
                    let ground = |l: &RelLit, pos: bool| {
                        let [a, b] = &l.args;
                        (var(rel_index(l.rel), val(a), val(b)), pos)
                    };
                    let mut clause: Vec<Lit> = rule
                        .premises
                        .iter()
                        .filter_map(|p| match p {
                            Premise::Rel(l) => Some(ground(l, !l.pos)),
                            Premise::Ne(..) => None,
                        })
                        .collect();
                    clause.push(ground(&rule.conclusion, rule.conclusion.pos));
                    clauses.push(clause);
                }
                let Some(k) = env.iter().position(|&v| v + 1 < n) else {
                    break;
                };
                env[k] += 1;
                env[..k].iter_mut().for_each(|v| *v = 0);
            }
        }
        found = satisfiable(&clauses, rels.len() * n * n);
        found
    });
    Ok(found)
}

/// Call `visit(block_of, blocks)` for each set partition of `0..k` (as
/// restricted growth strings) until it returns `true`. `k = 0` visits the
/// empty partition once.
fn for_each_partition(k: usize, visit: &mut dyn FnMut(&[usize], usize) -> bool) {
    fn go(
        block: &mut Vec<usize>,
        k: usize,
        blocks: usize,
        visit: &mut dyn FnMut(&[usize], usize) -> bool,
    ) -> bool {
        if block.len() == k {
            return visit(block, blocks);
        }
        for b in 0..=blocks {
            block.push(b);
            let more = if b == blocks { blocks + 1 } else { blocks };
            let done = go(block, k, more, visit);
            block.pop();
            if done {
                return true;
            }
        }
        false
    }
    go(&mut Vec::with_capacity(k), k, 0, visit);
}

/// A plain DPLL over `vars` boolean variables. The instances are tiny: a few
/// relations over at most `MAX_EXTREMA` elements.
fn satisfiable(clauses: &[Vec<Lit>], vars: usize) -> bool {
    fn solve(clauses: &[Vec<Lit>], assign: &mut [Option<bool>]) -> bool {
        // Unit propagation to a fixpoint; the trail is undone before returning.
        let mut trail = Vec::new();
        let consistent = 'propagate: loop {
            let mut changed = false;
            for c in clauses {
                let mut open = None;
                let mut open_count = 0;
                let mut sat = false;
                for &(v, pos) in c {
                    match assign[v] {
                        Some(b) if b == pos => {
                            sat = true;
                            break;
                        }
                        Some(_) => {}
                        None => {
                            open_count += 1;
                            open = Some((v, pos));
                        }
                    }
                }
                match (sat, open_count, open) {
                    (true, _, _) => {}
                    (false, 0, _) => break 'propagate false,
                    (false, 1, Some((v, pos))) => {
                        assign[v] = Some(pos);
                        trail.push(v);
                        changed = true;
                    }
                    _ => {}
                }
            }
            if !changed {
                break true;
            }
        };
        let result = consistent
            && match assign.iter().position(Option::is_none) {
                None => true,
                Some(v) => [true, false].into_iter().any(|b| {
                    assign[v] = Some(b);
                    let r = solve(clauses, assign);
                    assign[v] = None;
                    r
                }),
            };
        for v in trail {
            assign[v] = None;
        }
        result
    }
    solve(clauses, &mut vec![None; vars])
}

#[cfg(test)]
mod tests;
