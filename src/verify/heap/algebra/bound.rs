//! A bound on what is held, read off the terms of the amounts.
//!
//! A guarded take stays one term of the amount it is taken from, so after
//! `exhale b ==> acc(x.f, 1/4)` and `exhale c ==> acc(x.f, 1/4)` a chunk holds
//! `1 - (b ? 1/4 : 0) - (c ? 1/4 : 0)`. That is read as a sum of units that count where
//! some conditions hold. What was taken and given back under the same conditions cancels,
//! and the sum grows by one with each take.
//!
//! The bound holds if it does when every condition goes against us. Where that is too
//! coarse, the e-graph is asked what the cases that go against it exclude ([`Question`]).
//!
//! The way through this file: a [`Reader`] turns terms into a [`Sum`]. [`Reader::parts`]
//! tells what that is at best, and what each case takes from it, and [`Reader::least`] and
//! [`Reader::decide`] answer from these alone. [`Question::weigh`] asks the graph about the
//! cases that are left, one at a time, so with at most quadratically many copies of the
//! graph. [`Says`] belongs to comparisons and not to the bound: what `x < y` tells about the
//! conditions in `x` and `y`, for the graph, which reads no sums.

use std::cell::OnceCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::number::Number;
use super::perm::known_real;
use crate::dhash::{HashMap, HashSet};
use crate::verify::context::{ProbeGraph, VerifyContext};
use crate::verify::egraph::{EGraph, FALSE, Id, Node, TRUE};
use crate::verify::heap::cond::Lit;
use crate::verify::lang::Symbolic;
use crate::vmir::{BinOp, Literal, Polarity};

/// Conditions that all hold: which class has which truth value, in order.
pub(super) type Conds = Vec<(Id, bool)>;

/// Whether some conditions all hold.
pub(super) type Case = (Conds, bool);

/// What a sum counts.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum Unit {
    One,
    /// An amount without structure, by e-class.
    Amount(Id),
    /// A difference of several units that counts as a whole ([`Reader::sums`]). Counting
    /// each of them under its conditions would double the sum with every choice.
    Sum(usize),
}

/// How often each unit counts where some conditions hold. Never zero.
type Sum = BTreeMap<(Conds, Unit), Number>;

/// The same without conditions, where nothing depends on one.
pub(super) type Weight = BTreeMap<Unit, Number>;

/// The most of each unit that one of these parts takes, of which only one counts, without the
/// part `except`. A unit that one of them does not have counts nothing there.
fn worst(parts: &[(Case, Weight)], group: &[usize], except: Option<usize>) -> Weight {
    let zero = Number::zero();
    let mut group = group.iter().filter(|&&part| Some(part) != except);
    let first = group.next().map(|&part| parts[part].1.clone());
    group.fold(first.unwrap_or_default(), |mut worst, &part| {
        let loss = &parts[part].1;
        for unit in worst.keys().chain(loss.keys()).copied().collect::<Vec<_>>() {
            let [old, new] = [&worst, loss].map(|weight| weight.get(&unit).unwrap_or(&zero));
            let most = old.max(new).clone();
            worst.insert(unit, most);
        }
        worst
    })
}

/// Add `factor * weight` to `to`.
fn add(to: &mut Weight, weight: &Weight, factor: &Number) {
    for (&unit, k) in weight {
        let total = to.entry(unit).or_insert_with(Number::zero);
        *total = total.plus(&k.times(factor));
        if total.is_zero() {
            to.remove(&unit);
        }
    }
}

/// `weight + factor * other`.
fn plus(mut weight: Weight, other: &Weight, factor: &Number) -> Weight {
    add(&mut weight, other, factor);
    weight
}

/// What is held at a location: the sum of these amounts, none of them negative, less what was
/// taken.
#[derive(Clone, Copy)]
pub(super) struct Held<'a> {
    pub(super) given: &'a [Id],
    pub(super) taken: Option<Id>,
}

impl<'a> Held<'a> {
    pub(super) fn just(given: &'a [Id]) -> Self {
        Held { given, taken: None }
    }
}

/// What is asked about the amounts that are held at a location.
#[derive(Clone, Copy)]
pub(super) enum Ask {
    /// Whether that is a positive share.
    Positive,
    /// Whether it is at least this.
    Covers(Id),
    /// Whether this, which nobody holds yet and so may be anything, is not negative.
    NotNegative(Id),
}

impl Ask {
    fn amount(self) -> Option<Id> {
        match self {
            Ask::Positive => None,
            Ask::Covers(amount) | Ask::NotNegative(amount) => Some(amount),
        }
    }

    /// The same about the term `amount` of another graph.
    fn of(self, amount: Option<Id>) -> Self {
        match (self, amount) {
            (Ask::Covers(_), Some(amount)) => Ask::Covers(amount),
            (Ask::NotNegative(_), Some(amount)) => Ask::NotNegative(amount),
            _ => self,
        }
    }

    fn strict(self) -> bool {
        matches!(self, Ask::Positive)
    }
}

/// The answer to `ask` where `pc` holds, by the terms alone.
pub(super) fn by_terms(graph: &EGraph, held: Held<'_>, ask: Ask, pc: &[Lit]) -> Option<bool> {
    let numbers = numbers(graph, held, ask);
    numbers.or_else(|| Reader::under(graph, pc).bound(held, ask).1)
}

/// The first of these, all where `pc` holds, that is positive by its terms. What their amounts
/// share is read once.
pub(super) fn first_positive<'a>(
    graph: &EGraph,
    each: impl IntoIterator<Item = Held<'a>>,
    pc: &[Lit],
) -> Option<usize> {
    let mut reader = Reader::under(graph, pc);
    let mut each = each.into_iter();
    each.position(|held| {
        let known = numbers(graph, held, Ask::Positive);
        known.or_else(|| reader.bound(held, Ask::Positive).1) == Some(true)
    })
}

/// The same of numbers, as most amounts are.
fn numbers(graph: &EGraph, held: Held<'_>, ask: Ask) -> Option<bool> {
    let number = |id| known_real(graph, id);
    if held.taken.is_some() {
        return None;
    }
    Some(match (held.given, ask) {
        (&[held], Ask::Positive) => number(held)?.is_positive(),
        (&[held], Ask::Covers(needed)) => number(needed)? <= number(held)?,
        ([], Ask::NotNegative(amount)) => !number(amount)?.is_negative(),
        _ => return None,
    })
}

/// The same, where the terms do not tell, if the e-graph can tell. `Some(false)`: it fails in a
/// case that the e-graph finds possible. Where no amount is needed nothing has to be held.
pub(super) fn decide(
    ctx: &mut VerifyContext<'_>,
    held: Held<'_>,
    ask: Ask,
    pc: &[Lit],
    weigh: bool,
) -> Option<bool> {
    let ids = held.given.iter().copied().chain(held.taken);
    let ids = ids.chain(ask.amount());
    let ids: Vec<Id> = ids.chain(pc.iter().map(|&(id, _)| id)).collect();
    let (graph, ids) = ctx.path_graph(&ids);
    let (ids, on_path) = ids.split_at(ids.len() - pc.len());
    let pc = pc
        .iter()
        .map(|&(_, polarity)| polarity == Polarity::Positive);
    let mut pc: Conds = on_path.iter().copied().zip(pc).collect();
    if graph.is_inconsistent() || truth(graph, &pc) == Some(false) {
        return Some(true);
    }
    pc.retain(|&(id, _)| graph.truth(id).is_none());
    let (given, rest) = ids.split_at(held.given.len());
    let (taken, amount) = rest.split_at(usize::from(held.taken.is_some()));
    let taken = taken.first().copied();
    let (held, ask) = (Held { given, taken }, ask.of(amount.first().copied()));
    let read = |graph: &EGraph, known: &Known| read(graph, held, ask, known);
    let mut known = Known::of(pc);
    // Nobody holds less than nothing, so it fails only where something is needed.
    if !ask.strict() {
        let mut reader = Reader::new(graph, &known);
        let needed = negated(&reader.left(Held::just(&[]), ask));
        known.cannot_be(reader.impossible(&needed, true, true));
    }
    let now = read(graph, &known);
    if now.holds == Some(true) || known.cases.is_empty() && now.holds.is_some() {
        return now.holds;
    }
    known.cannot_be(now.impossible);
    let copy = || Question {
        graph: ProbeGraph::clone_of(graph),
        known: Known {
            exclude: known.exclude.clone(),
            ..Known::default()
        },
        read: &read,
    };
    // Where they can all be together, nothing is learned from each.
    if known.cases.is_empty() && !now.against.is_empty() && copy().fails_with(&now.against) {
        return Some(false);
    }
    copy()
        .weigh(known.cases, now.against, weigh)
        .unwrap_or_else(Some)
}

/// A comparison of `0` with a sum: whether it holds, or what there is to compare.
pub(super) enum Side {
    Known(bool),
    Open(Weight),
}

/// What `x < y`, or `x == y`, says about the conditions in two amounts.
pub(super) enum Says {
    /// The same as this.
    Side(Side),
    /// They differ by what one condition tells: that condition, and the comparison where it
    /// holds and where not.
    Choice(Conds, [Side; 2]),
    /// Of `x < y`: it holds just if one of these cases does. All these conditions hold then, too.
    Any(Conds, Vec<Case>),
    /// Of `x == y`: it holds just if neither is below the other. They are the same, too, where one
    /// of these conditions fails.
    Neither(Conds),
    /// If it holds, or does not, the cases that then cannot be, or not two of them together.
    Never(Vec<(bool, Vec<Case>)>),
}

/// What `x < y`, or `x == y`, says where `pc` holds. With `two`, also which two cases cannot be
/// together. There can be as many of them as pairs of addends.
pub(super) fn compare(graph: &EGraph, op: BinOp, x: Id, y: &[Id], pc: &[Lit], two: bool) -> Says {
    compared(&mut Reader::under(graph, pc), op, x, y, two)
}

/// The same of several pairs, on every path. What their amounts share is read once: all holders
/// of a location have the same takes behind them.
pub(super) fn compare_each(graph: &EGraph, op: BinOp, pairs: &[[Id; 2]]) -> Vec<Says> {
    let reader = &mut Reader::under(graph, &[]);
    let says = pairs.iter();
    says.map(|&[x, y]| compared(reader, op, x, &[y], true))
        .collect()
}

fn compared(reader: &mut Reader, op: BinOp, x: Id, y: &[Id], two: bool) -> Says {
    let (one, always, mut left) = (Number::one(), Conds::new(), Sum::new());
    let mut parts = 0;
    for &amount in y {
        let amount = reader.amount(amount);
        parts += amount.len();
        reader.add(&mut left, &always, &amount, &one);
    }
    let x = reader.amount(x);
    parts += x.len();
    reader.add(&mut left, &always, &x, &-&one);
    let mut conds = left.keys().map(|(conds, _)| conds);
    let conds = conds.find(|conds| !conds.is_empty()).cloned();
    let conds = conds.filter(|first| {
        left.keys()
            .all(|(conds, _)| conds.is_empty() || conds == first)
    });
    if let Some(conds) = conds {
        let sides = [true, false].map(|there| {
            let mut side = Sum::new();
            for ((inner, unit), k) in &left {
                if there || inner.is_empty() {
                    reader.put(&mut side, always.clone(), *unit, k.clone());
                }
            }
            reader.compared(op, &side)
        });
        if let [Some(there), Some(elsewhere)] = sides {
            let term = reader.terms.get(&conds).map(|&term| vec![term]);
            return Says::Choice(term.unwrap_or(conds), [there, elsewhere]);
        }
    } else if let Some(side) = reader.compared(op, &left)
        && (matches!(side, Side::Known(_)) || left.len() < parts)
    {
        // There is nothing to say but whether it holds, or what is left of the two if they have
        // something in common: `1 < p + 1` is `0 < p`.
        return Says::Side(side);
    }
    if left.keys().all(|(conds, _)| conds.is_empty()) {
        // Neither amount has more than one case, so there is no condition to say anything
        // about, and each term more makes Z3 slower.
        return Says::Never(Vec::new());
    }
    let conds = left.keys().map(|(conds, _)| conds.clone());
    let in_all = conds.reduce(|mut all, conds| {
        all.retain(|cond| conds.contains(cond));
        all
    });
    let in_all = in_all.unwrap_or_default();
    if op == BinOp::Eq {
        return Says::Neither(in_all);
    }
    if let Some(cases) = reader.any_of(&left) {
        return Says::Any(in_all, cases);
    }
    // What `y` has more is positive just if the comparison holds.
    let never = [false, true].into_iter().flat_map(|holds| {
        let cases = reader.impossible(&left, holds, two).into_iter();
        cases.map(move |cases| (holds, cases))
    });
    Says::Never(never.collect())
}

/// What this amount is, if its terms add up to the same on every path.
pub(super) fn on_every_path(graph: &EGraph, amount: Id) -> Option<Weight> {
    without_conditions(&Reader::under(graph, &[]).amount(amount))
}

fn without_conditions(sum: &Sum) -> Option<Weight> {
    let plain = sum
        .iter()
        .map(|((conds, unit), k)| conds.is_empty().then(|| (*unit, k.clone())));
    plain.collect()
}

fn negated(sum: &Sum) -> Sum {
    sum.iter().map(|(key, k)| (key.clone(), -k)).collect()
}

/// A bound in a copy of the graph, where what must be for it to fail is assumed.
struct Question<'q, 'b> {
    graph: ProbeGraph<'b>,
    known: Known,
    read: &'q dyn Fn(&EGraph, &Known) -> Reading,
}

impl Question<'_, '_> {
    fn copy(&self) -> Self {
        Question {
            graph: ProbeGraph::clone_of(&self.graph),
            known: self.known.clone(),
            read: self.read,
        }
    }

    fn reading(&self) -> Reading {
        (self.read)(&self.graph, &self.known)
    }

    /// Assume `cases`, what follows, and what then has to be for the bound to fail: how it
    /// reads then. `None`: it holds, or they cannot be.
    fn assume(&mut self, cases: &[Case]) -> Option<Reading> {
        let mut cases = cases.to_vec();
        loop {
            let literals = literals(&mut self.graph, &cases);
            self.known.cases.append(&mut cases);
            let possible = self.graph.assume(&literals);
            let reading = possible.then(|| self.reading());
            let reading = reading.filter(|reading| reading.holds != Some(true))?;
            for never in &reading.impossible {
                if let [(conds, holds)] = &never[..] {
                    let case = (conds.clone(), !holds);
                    if truth(&self.graph, conds).is_none() && !self.known.cases.contains(&case) {
                        cases.push(case);
                    }
                }
            }
            if cases.is_empty() {
                return Some(reading);
            }
        }
    }

    /// Whether the bound fails where these are, as they can be.
    fn fails_with(mut self, cases: &[Case]) -> bool {
        self.assume(cases).is_some_and(|now| now.fails())
    }

    /// Whether `case` can be: what is known then, or nothing, and then its opposite is known.
    /// `Err`: the bound is settled. It is not said to fail where one of `undecided` still is.
    fn consider(&mut self, case: &Case, undecided: &[Id]) -> Result<Option<Self>, bool> {
        let mut then = self.copy();
        match then.assume(std::slice::from_ref(case)) {
            Some(reading)
                if reading.fails()
                    && (undecided.iter()).all(|&cond| then.graph.truth(cond).is_some()) =>
            {
                Err(false)
            }
            Some(_) => Ok(Some(then)),
            None => match self.assume(&[(case.0.clone(), !case.1)]) {
                Some(_) => Ok(None),
                None => Err(true),
            },
        }
    }

    /// Where the cases that go against the bound are too many, they are weighed: one without
    /// which the bound holds must be, one that cannot be is not, and of two that exclude each
    /// other only one counts. It is over with the first one in which the bound fails and
    /// nothing is open. Without `each` this is left out: whoever asks about one holder of many
    /// asks about all of them next, and only then is it worth a copy of the graph for each case.
    fn weigh(
        mut self,
        known: Vec<Case>,
        mut against: Vec<Case>,
        each: bool,
    ) -> Result<Option<bool>, bool> {
        if !known.is_empty() {
            // If the bound fails with these alone, it is open whether they can all be.
            let Some(now) = self.assume(&known) else {
                return Ok(Some(true));
            };
            against = now.against;
            if !against.is_empty() && self.copy().fails_with(&against) {
                return Ok(Some(false));
            }
        }
        // The same with every open condition false: a holder at another address has nothing then.
        let none = self.reading().open.into_iter();
        let none: Vec<Case> = none.map(|cond| (vec![(cond, true)], false)).collect();
        if !none.is_empty() && self.copy().fails_with(&none) {
            return Ok(Some(false));
        }
        if !each {
            return Ok(None);
        }
        for (i, case) in against.iter().enumerate() {
            if let Some(then) = self.consider(case, &[])? {
                // Also of those before it: that `x` is `y` tells where it is held, but that it
                // is not held there does not tell that it is not `y`.
                let others = against.iter().enumerate().filter(|&(j, _)| j != i);
                let excluded =
                    others.filter(|(_, (conds, holds))| truth(&then.graph, conds) == Some(!holds));
                for (_, other) in excluded {
                    let pair = [other.clone(), case.clone()];
                    if !self.known.exclude.contains(&pair) {
                        self.known.exclude.push([case.clone(), other.clone()]);
                    }
                }
                if self.reading().holds == Some(true) {
                    return Ok(Some(true));
                }
            }
        }
        // What is left are conditions inside of those. One that is learned can settle others, so
        // then all are asked again. A value that one has beside what was found possible is
        // possible, too. Last come those that no longer matter: `b` in `b && c`, where `c`
        // turned out false, but maybe only because `b` cannot be. While one is open the bound is
        // not said to fail: the answer would depend on which of them is asked first.
        let mut open: Vec<Id> = Vec::new();
        'learned: loop {
            let mut gone = open;
            open = self.reading().open;
            gone.retain(|cond| self.graph.truth(*cond).is_none() && !open.contains(cond));
            open.extend(&gone);
            let mut possible = HashSet::default();
            for case in open.iter().flat_map(|&cond| [(cond, true), (cond, false)]) {
                if possible.contains(&case) {
                    continue;
                }
                let Some(then) = self.consider(&(vec![case], true), &open)? else {
                    continue 'learned;
                };
                let beside = |&cond: &Id| Some((cond, then.graph.truth(cond)?));
                possible.extend(open.iter().filter_map(beside));
            }
            return Ok(self.reading().holds);
        }
    }
}

/// Whether these conditions all hold.
fn truth(graph: &EGraph, conds: &Conds) -> Option<bool> {
    let is = |&(id, holds): &(Id, bool)| graph.truth(id).map(|truth| truth == holds);
    if conds.iter().any(|cond| is(cond) == Some(false)) {
        return Some(false);
    }
    conds
        .iter()
        .all(|cond| is(cond) == Some(true))
        .then_some(true)
}

/// What is known besides the graph.
#[derive(Clone, Default)]
struct Known {
    cases: Vec<Case>,
    /// Pairs of cases that cannot be together.
    exclude: Vec<[Case; 2]>,
}

impl Known {
    fn of(conds: Conds) -> Self {
        Known {
            cases: conds.into_iter().map(|cond| (vec![cond], true)).collect(),
            ..Known::default()
        }
    }

    /// Each of these cannot be, or not two of them together.
    fn cannot_be(&mut self, impossible: Vec<Vec<Case>>) {
        for cases in impossible {
            match <[Case; 2]>::try_from(cases) {
                Ok(pair) => self.exclude.push(pair),
                Err(one) => {
                    let one = one.into_iter();
                    self.cases.extend(one.map(|(conds, holds)| (conds, !holds)));
                }
            }
        }
    }
}

/// What the terms say about a bound.
struct Reading {
    /// Whether it holds, whatever is open.
    holds: Option<bool>,
    /// The cases that go against a bound that is not known to hold.
    against: Vec<Case>,
    /// The cases that cannot be if it fails, or not two of them together.
    impossible: Vec<Vec<Case>>,
    /// The conditions that are not known in what is left and in the cases that are assumed, as
    /// they were read: what was taken last comes first.
    open: Vec<Id>,
    /// Whether nothing is open in the amounts.
    settled: bool,
}

impl Reading {
    /// Whether the bound fails, and no condition is open that could exclude this.
    fn fails(&self) -> bool {
        self.holds == Some(false) && self.settled
    }
}

/// Read the answer to `ask` in a graph.
fn read(graph: &EGraph, held: Held<'_>, ask: Ask, known: &Known) -> Reading {
    let mut reader = Reader::new(graph, known);
    let (left, holds) = reader.bound(held, ask);
    let against = match holds {
        Some(true) => Vec::new(),
        _ => {
            let (_, parts, _) = reader.parts(&left, false);
            parts.into_iter().map(|(case, _)| case).collect()
        }
    };
    let impossible = match holds {
        Some(true) => Vec::new(),
        _ if ask.strict() => reader.impossible(&left, false, true),
        _ => reader.impossible(&negated(&left), true, true),
    };
    let settled = reader.open.is_empty();
    let mut matter = HashSet::default();
    reader.conds_in(&left, &mut matter, &mut HashSet::default());
    for &(cond, _) in reader.cases.iter().flat_map(|(conds, _)| conds) {
        matter.insert(cond);
    }
    reader.open.retain(|cond| matter.contains(cond));
    Reading {
        holds,
        against,
        impossible,
        open: reader.open,
        settled,
    }
}

/// Reads terms. Follows them as they were built: the members of a class can refer back to it.
struct Reader<'g, 'b> {
    graph: &'g EGraph<'b>,
    /// The path condition. It can be long, and most terms have none of its conditions, so these
    /// are not made cases for each question.
    path: &'g [Lit],
    cases: Vec<Case>,
    exclude: Vec<[Case; 2]>,
    /// The differences that count as a whole, each with what it and its negation are at least.
    sums: Vec<(Sum, [OnceCell<Option<Weight>>; 2])>,
    amounts: HashMap<Id, Rc<Sum>>,
    /// Whether an amount is positive, if its terms tell.
    positives: HashMap<Id, Option<bool>>,
    conds: HashMap<(Id, bool), Option<Conds>>,
    /// The term that is each conjunction: the e-graph does not know another order of it.
    terms: BTreeMap<Conds, (Id, bool)>,
    /// Which conditions have to do with each other, as a forest: one is inside of the other, or
    /// a known case, or a pair of which only one can be, has both. Kept while they are read,
    /// since every question about two parts of a sum needs it.
    related: HashMap<Id, Id>,
    /// The amounts without structure that are not negative, and whether positive.
    signs: HashMap<Id, bool>,
    /// Units that are not negative, as what a chunk holds.
    held: HashSet<Unit>,
    /// Sums that are positive and do not show it, as what is left of an amount after a share of
    /// it was taken, and what each is at most.
    positive: Vec<(Sum, Weight)>,
    open: Vec<Id>,
}

impl<'g, 'b> Reader<'g, 'b> {
    fn new(graph: &'g EGraph<'b>, known: &Known) -> Self {
        let case = |(conds, holds): &Case| {
            let conds = conds.iter().map(|&(id, holds)| (graph.find(id), holds));
            (BTreeSet::from_iter(conds).into_iter().collect(), *holds)
        };
        let mut reader = Reader {
            graph,
            path: &[],
            cases: known.cases.iter().map(case).collect(),
            exclude: (known.exclude.iter())
                .map(|pair| pair.each_ref().map(case))
                .collect(),
            sums: Vec::new(),
            amounts: HashMap::default(),
            positives: HashMap::default(),
            conds: HashMap::default(),
            terms: BTreeMap::new(),
            related: HashMap::default(),
            signs: HashMap::default(),
            held: HashSet::default(),
            positive: Vec::new(),
            open: Vec::new(),
        };
        let conds = |case: &Case| case.0.clone();
        let together = reader.cases.iter().map(conds);
        let pairs = reader.exclude.iter();
        let together = together.chain(pairs.map(|pair| pair.iter().flat_map(conds).collect()));
        for conds in together.collect::<Vec<Conds>>() {
            reader.relate(conds.into_iter().map(|(id, _)| id));
        }
        reader
    }

    fn under(graph: &'g EGraph<'b>, path: &'g [Lit]) -> Self {
        Reader {
            path,
            ..Self::new(graph, &Known::default())
        }
    }

    /// The sum that `ask` is about ([`Self::left`]), and the answer.
    fn bound(&mut self, held: Held<'_>, ask: Ask) -> (Sum, Option<bool>) {
        let (given, taken) = (held.given, held.taken);
        // One that is known to be something settles it, without going through what it is.
        if ask.strict()
            && taken.is_none()
            && given
                .iter()
                .any(|&held| self.less(None, held) == Some(true))
        {
            return (Sum::new(), Some(true));
        }
        let left = self.left(held, ask);
        let holds = self.decide(&left, ask.strict());
        if holds == Some(true) {
            return (left, holds);
        }
        // Where the terms leave open whether a holder has less than nothing, it has nothing.
        let mut sure = given.to_vec();
        sure.retain(|&held| {
            let held = self.amount(held);
            self.decide(&held, false) == Some(true)
        });
        let without = sure.len() < given.len() && {
            let left = self.left(
                Held {
                    given: &sure,
                    taken,
                },
                ask,
            );
            self.decide(&left, ask.strict()) == Some(true)
        };
        (left, if without { Some(true) } else { holds })
    }

    /// What must not be negative, or must be positive: what is left of what is held.
    fn left(&mut self, held: Held<'_>, ask: Ask) -> Sum {
        let (one, always, mut left) = (Number::one(), Conds::new(), Sum::new());
        if let Some(taken) = held.taken {
            let taken = self.amount(taken);
            self.add(&mut left, &always, &taken, &-&one);
        }
        for &held in held.given {
            let held = self.amount(held);
            self.holds(&held);
            self.add(&mut left, &always, &held, &one);
        }
        if let Some(amount) = ask.amount() {
            let factor = match ask {
                Ask::Covers(_) => -&one,
                _ => one,
            };
            let amount = self.amount(amount);
            self.add(&mut left, &always, &amount, &factor);
        }
        left
    }

    /// This amount is not negative: what that says about its unit, if it was not known.
    fn holds(&mut self, amount: &Sum) -> Option<Unit> {
        match amount.iter().collect::<Vec<_>>()[..] {
            [((conds, unit), k)]
                if conds.is_empty() && k.is_positive() && self.held.insert(*unit) =>
            {
                Some(*unit)
            }
            _ => None,
        }
    }

    /// A sum with the ones that count as a whole in it taken apart: what a holder has where it
    /// sits at the location is a sum under that, and only both conditions say that something
    /// is there. Not the ones inside of these, whose cases multiply.
    fn opened(&self, sum: &Sum) -> Option<Sum> {
        // Most sums have none, as those at each inhale.
        let whole = |(_, unit): &(Conds, Unit)| matches!(unit, Unit::Sum(_));
        if !sum.keys().any(whole) {
            return None;
        }
        let mut opened = Sum::new();
        for ((conds, unit), k) in sum {
            let Unit::Sum(index) = unit else {
                self.put(&mut opened, conds.clone(), *unit, k.clone());
                continue;
            };
            for ((inner, unit), factor) in &self.sums[*index].0 {
                if let Some(both) = self.both(conds, inner) {
                    self.put(&mut opened, both, *unit, factor.times(k));
                }
            }
        }
        Some(opened)
    }

    /// The conditions in a sum, also in the sums that count as a whole there.
    fn conds_in(&self, sum: &Sum, conds: &mut HashSet<Id>, seen: &mut HashSet<usize>) {
        for (under, unit) in sum.keys() {
            conds.extend(under.iter().map(|&(cond, _)| cond));
            if let Unit::Sum(index) = unit
                && seen.insert(*index)
            {
                self.conds_in(&self.sums[*index].0, conds, seen);
            }
        }
    }

    /// Both, or `None` when they exclude each other.
    fn both(&self, a: &Conds, b: &Conds) -> Option<Conds> {
        let mut all = [&a[..], b].concat();
        // Where `b` holds, `!(b && c)` is `!c`.
        while let Some((at, left)) =
            (0..all.len()).find_map(|at| Some((at, self.left_of(&all, at)?)))
        {
            all.remove(at);
            all.extend(left?);
        }
        all.sort_unstable();
        all.dedup();
        let agree = all.windows(2).all(|pair| pair[0].0 != pair[1].0);
        let within = |case: &Conds| case.iter().all(|cond| all.contains(cond));
        let mut never = self.cases.iter().filter(|(_, holds)| !holds);
        (agree && !never.any(|(case, _)| within(case))).then_some(all)
    }

    /// The condition `at` of these is that not all of some conditions hold, and the others say of
    /// all but one of those whether they do: what it still says. The inner `None`: it cannot be.
    fn left_of(&self, all: &Conds, at: usize) -> Option<Option<Conds>> {
        let (class, holds) = all[at];
        let conds = self.conds.get(&(class, !holds))?.as_ref()?;
        if conds.len() < 2 {
            return None;
        }
        if conds.iter().any(|&(id, holds)| all.contains(&(id, !holds))) {
            return Some(Some(Conds::new()));
        }
        let left = conds.iter().filter(|cond| !all.contains(cond));
        match left.collect::<Vec<_>>()[..] {
            [] => Some(None),
            [&(id, holds)] => Some(Some(vec![(id, !holds)])),
            _ => None,
        }
    }

    /// `sum + factor * what`, where `conds` hold.
    fn add(&mut self, sum: &mut Sum, conds: &Conds, what: &Sum, factor: &Number) {
        if conds.is_empty() || what.len() == 1 {
            for ((inner, unit), k) in what {
                if let Some(conds) = self.both(conds, inner) {
                    self.put(sum, conds, *unit, k.times(factor));
                }
            }
        } else if !what.is_empty() && self.both(conds, conds).is_some() {
            let index = self.sums.iter().position(|(sum, _)| sum == what);
            let index = index.unwrap_or_else(|| {
                self.sums.push((what.clone(), Default::default()));
                self.sums.len() - 1
            });
            self.put(sum, conds.clone(), Unit::Sum(index), factor.clone());
        }
    }

    fn put(&self, sum: &mut Sum, conds: Conds, unit: Unit, k: Number) {
        match (&conds[..], unit) {
            ([], Unit::Sum(index)) => {
                for ((conds, unit), inner) in &self.sums[index].0 {
                    self.put(sum, conds.clone(), *unit, inner.times(&k));
                }
                return;
            }
            // What counts where `b` holds and where not counts always.
            (&[(id, holds)], Unit::One | Unit::Amount(_)) => {
                let elsewhere = (vec![(id, !holds)], unit);
                if let Some(other) = sum.remove(&elsewhere) {
                    self.put(sum, elsewhere.0, unit, other.plus(&-&k));
                    return self.put(sum, Vec::new(), unit, k);
                }
            }
            // The same with more conditions beside it: `b && c` and `b && !c` are `b`.
            _ => {
                for i in 0..conds.len() {
                    let mut elsewhere = (conds.clone(), unit);
                    elsewhere.0[i].1 = !conds[i].1;
                    if sum.get(&elsewhere) == Some(&k) {
                        sum.remove(&elsewhere);
                        elsewhere.0.remove(i);
                        return self.put(sum, elsewhere.0, unit, k);
                    }
                }
                // Also where `b` is that several conditions hold. What is taken in a branch and
                // on the paths around it is one term then, and not two for each question.
                let fail = conds.iter().filter_map(|&(class, holds)| {
                    let all = self.conds.get(&(class, !holds))?.as_ref()?;
                    (all.len() > 1).then(|| (vec![(class, holds)], all.clone()))
                });
                let hold = self.terms.iter().filter(|(all, _)| {
                    all.len() <= conds.len() && all.iter().all(|cond| conds.contains(cond))
                });
                let hold = hold.map(|(all, &(class, is))| (all.clone(), vec![(class, !is)]));
                for (these, others) in fail.chain(hold) {
                    let mut beside = conds.clone();
                    beside.retain(|cond| !these.contains(cond));
                    let mut elsewhere = [&beside[..], &others].concat();
                    elsewhere.sort_unstable();
                    let elsewhere = (elsewhere, unit);
                    if sum.get(&elsewhere) == Some(&k) {
                        sum.remove(&elsewhere);
                        return self.put(sum, beside, unit, k);
                    }
                }
            }
        }
        let key = (conds, unit);
        let total = sum
            .remove(&key)
            .map_or_else(|| k.clone(), |old| old.plus(&k));
        if !total.is_zero() {
            sum.insert(key, total);
        }
    }

    /// What the sum, or its negation, is at best, each case that goes against it with what it
    /// takes from that, and whether the signs of all amounts are known.
    fn parts(&self, sum: &Sum, negated: bool) -> (Weight, Vec<(Case, Weight)>, bool) {
        let (one, mut best) = (Number::one(), Weight::new());
        let (mut parts, mut signed) = (Vec::new(), true);
        let mut weights: BTreeMap<&Conds, Weight> = BTreeMap::new();
        for ((conds, unit), k) in sum {
            let k = if negated { -k } else { k.clone() };
            let all = weights.entry(conds).or_default();
            match unit {
                Unit::Sum(index) => {
                    let ((sum, least), negated) = (&self.sums[*index], k.is_negative());
                    let least = &least[usize::from(negated)];
                    let least = least.get_or_init(|| self.least(sum, negated));
                    signed &= least.is_some();
                    least.iter().for_each(|least| add(all, least, &k.abs()));
                }
                _ => add(all, &Weight::from([(*unit, k)]), &one),
            }
        }
        for (conds, mut weight) in weights {
            if conds.is_empty() {
                add(&mut best, &weight, &one);
                continue;
            }
            let counted = |unit: &Unit| self.not_negative(*unit, &one);
            let gain = weight.values().all(Number::is_positive) || self.known(&weight, false);
            if gain && weight.keys().all(counted) {
                add(&mut best, &weight, &one);
            } else {
                weight.retain(|&unit, k| !self.not_negative(unit, k));
                signed &= weight
                    .iter()
                    .all(|(unit, k)| k.is_negative() && counted(unit));
                weight.values_mut().for_each(|k| *k = -&*k);
            }
            if !weight.is_empty() {
                parts.push(((conds.clone(), !gain), weight));
            }
        }
        (best, parts, signed)
    }

    /// The cases of which each makes the sum positive, if it is not where none of them is.
    fn any_of(&mut self, sum: &Sum) -> Option<Vec<Case>> {
        let cases = self.impossible(sum, false, false).into_iter().flatten();
        let cases: Vec<Case> = cases.collect();
        for (conds, _) in &cases {
            self.relate(conds.iter().map(|&(id, _)| id));
        }
        let none = cases.iter().map(|(conds, holds)| (conds.clone(), !holds));
        let positive = self.assuming(none.collect(), None, |reader| {
            let mut rest = sum.clone();
            rest.retain(|(conds, _), _| reader.both(conds, &Vec::new()).is_some());
            reader.decide(&rest, true)
        });
        (!cases.is_empty() && positive == Some(false)).then_some(cases)
    }

    /// If a sum is `positive`, or is not, the cases that then cannot be, and with `two` also
    /// which two of them cannot be together.
    fn impossible(&mut self, sum: &Sum, positive: bool, two: bool) -> Vec<Vec<Case>> {
        self.assuming(Vec::new(), positive.then_some(sum), |reader| {
            let mut cannot = reader.cannot_be(sum, positive, two);
            if let Some(opened) = reader.opened(sum) {
                cannot.extend(reader.cannot_be(&opened, positive, two));
            }
            cannot
        })
    }

    /// The answer to `ask` if these cases are and `held` is not negative. What sums are at least
    /// is worked out anew for that, and not kept: the reader goes on to other questions.
    fn assuming<T>(
        &mut self,
        cases: Vec<Case>,
        held: Option<&Sum>,
        ask: impl FnOnce(&Self) -> T,
    ) -> T {
        let known = self.cases.len();
        let held = held.and_then(|held| self.holds(held));
        if cases.is_empty() && held.is_none() {
            return ask(self);
        }
        self.cases.extend(cases);
        let least = self.sums.iter_mut().map(|(_, least)| std::mem::take(least));
        let least: Vec<_> = least.collect();
        let answer = ask(self);
        for ((_, now), least) in self.sums.iter_mut().zip(least) {
            *now = least;
        }
        self.cases.truncate(known);
        held.iter().for_each(|held| {
            self.held.remove(held);
        });
        answer
    }

    fn cannot_be(&self, sum: &Sum, positive: bool, two: bool) -> Vec<Vec<Case>> {
        let (best, parts, signed) = self.parts(sum, positive);
        if !signed {
            return Vec::new();
        }
        // What is positive is not at most nothing, what is not is not more than that.
        let strict = !positive;
        let (one, groups) = (Number::one(), self.groups(&parts));
        let (mut least, mut gains) = (best, Vec::new());
        for (index, group) in groups.iter().enumerate() {
            let worst = worst(&parts, group, None);
            add(&mut least, &worst, &-&one);
            // What it is more without a case.
            for &part in group {
                let gain = plus(
                    worst.clone(),
                    &self::worst(&parts, group, Some(part)),
                    &-&one,
                );
                gains.push((part, index, gain));
            }
        }
        gains.sort_unstable_by_key(|&(part, ..)| part);
        let (mut impossible, mut open) = (Vec::new(), Vec::new());
        for (part, group, gain) in &gains {
            let ((conds, holds), _) = &parts[*part];
            let case = (conds.clone(), !holds);
            let least = plus(least.clone(), gain, &one);
            if self.known(&least, strict) {
                impossible.push(vec![case]);
                continue;
            }
            if !two {
                continue;
            }
            for (other, beside, before) in &open {
                if beside != group && self.known(&plus(Weight::clone(before), gain, &one), strict) {
                    // Without `b` there is no `b && c`: then the first alone cannot be.
                    let implies = |a: &Case, b: &Case| self.excluded(a, &(b.0.clone(), !b.1));
                    impossible.push(match (implies(&case, other), implies(other, &case)) {
                        (true, _) => vec![case.clone()],
                        (_, true) => vec![Case::clone(other)],
                        _ => vec![case.clone(), Case::clone(other)],
                    });
                }
            }
            open.push((case, *group, least));
        }
        impossible
    }

    /// Whether two cases cannot be together.
    fn excluded(&self, a: &Case, b: &Case) -> bool {
        let within = |a: &Conds, b: &Conds| a.iter().all(|cond| b.contains(cond));
        (match (a, b) {
            ((a, true), (b, true)) => self.both(a, b).is_none(),
            ((a, true), (b, false)) => within(b, a),
            ((a, false), (b, true)) => within(a, b),
            _ => false,
        }) || (self.exclude.iter()).any(|[x, y]| (x, y) == (a, b) || (x, y) == (b, a))
    }

    /// These in groups of cases that exclude each other. Only cases that have to do with a common
    /// condition can, and usually none have: the addresses of many holders.
    fn groups(&self, parts: &[(Case, Weight)]) -> Vec<Vec<usize>> {
        let mut groups: Vec<Vec<usize>> = Vec::new();
        let mut with: HashMap<Id, BTreeSet<usize>> = HashMap::default();
        for (part, (case, _)) in parts.iter().enumerate() {
            let about = case.0.iter().map(|&(id, _)| root(&self.related, id));
            let about: BTreeSet<Id> = about.collect();
            let near = about.iter().filter_map(|id| with.get(id)).flatten();
            let near: BTreeSet<usize> = near.copied().collect();
            let excluded = |&other: &usize| self.excluded(case, &parts[other].0);
            let group = near.into_iter().find(|&g| groups[g].iter().all(excluded));
            let group = group.unwrap_or_else(|| {
                groups.push(Vec::new());
                groups.len() - 1
            });
            groups[group].push(part);
            for id in about {
                with.entry(id).or_default().insert(group);
            }
        }
        groups
    }

    /// These conditions have to do with each other.
    fn relate(&mut self, conds: impl IntoIterator<Item = Id>) {
        let roots = conds.into_iter().map(|id| root(&self.related, id));
        let roots: BTreeSet<Id> = roots.collect();
        let mut roots = roots.into_iter();
        if let Some(first) = roots.next() {
            self.related.extend(roots.map(|other| (other, first)));
        }
    }

    /// What the sum, or its negation, is at least. Of cases that exclude each other only
    /// one counts. `None`: no bound, since the sign of an amount is not known.
    fn least(&self, sum: &Sum, negated: bool) -> Option<Weight> {
        let (mut least, parts, signed) = self.parts(sum, negated);
        for group in self.groups(&parts) {
            add(&mut least, &worst(&parts, &group, None), &-&Number::one());
        }
        signed.then_some(least)
    }

    /// Whether `0 <= sum`, or `0 < sum`.
    fn decide(&self, sum: &Sum, strict: bool) -> Option<bool> {
        if self.positive.iter().any(|(positive, _)| positive == sum) {
            return Some(true);
        }
        // A number, as most amounts are.
        if let Some(((conds, Unit::One), number)) = sum.first_key_value()
            && conds.is_empty()
            && sum.len() == 1
        {
            return Some(number.is_positive());
        }
        let known = |negated: bool, strict: bool| {
            let least = self.least(sum, negated);
            least.is_some_and(|least| self.known(&least, strict))
        };
        match known(false, strict) {
            true => Some(true),
            false => known(true, !strict).then_some(false),
        }
    }

    /// `0 < sum`, or `0 == sum`. `None` if there are conditions in what is not known.
    fn compared(&self, op: BinOp, sum: &Sum) -> Option<Side> {
        let known = match (op, self.decide(sum, true)) {
            (BinOp::LtR, positive) => positive,
            _ if sum.is_empty() => Some(true),
            (_, Some(true)) => Some(false),
            _ => (self.decide(&negated(sum), true) == Some(true)).then_some(false),
        };
        let open = || without_conditions(sum).map(Side::Open);
        known.map(Side::Known).or_else(open)
    }

    /// Whether `0 <= k * unit`.
    fn not_negative(&self, unit: Unit, k: &Number) -> bool {
        match (unit, k.is_positive()) {
            (Unit::One, positive) => positive,
            (Unit::Amount(id), true) => self.signs.contains_key(&id) || self.held.contains(&unit),
            (Unit::Amount(id), false) => self.less(None, id) == Some(false),
            (Unit::Sum(_), _) => false,
        }
    }

    fn known(&self, weight: &Weight, strict: bool) -> bool {
        let not_negative = |weight: &Weight| {
            let mut units = weight.iter();
            units.all(|(&unit, k)| self.not_negative(unit, k))
        };
        let positive = |(unit, k): (&Unit, &Number)| match unit {
            Unit::Amount(id) => k.is_positive() && self.signs.get(id) == Some(&true),
            _ => true,
        };
        not_negative(weight) && (!strict || weight.iter().any(positive))
            || (self.positive.iter())
                .any(|(_, most)| not_negative(&plus(weight.clone(), most, &-&Number::one())))
    }

    /// Whether an amount is positive, if its terms tell.
    fn is_positive(&mut self, id: Id) -> Option<bool> {
        if let Some(known) = self.positives.get(&id) {
            return *known;
        }
        let amount = self.amount(id);
        let known = self.decide(&amount, true);
        self.positives.insert(id, known);
        known
    }

    fn amount(&mut self, id: Id) -> Rc<Sum> {
        if let Some(amount) = self.amounts.get(&id) {
            return Rc::clone(amount);
        }
        let (graph, one, always) = (self.graph, Number::one(), Conds::new());
        let mut sum = Sum::new();
        if let Some(value) = known_real(graph, id) {
            self.put(&mut sum, always, Unit::One, value);
            return Rc::new(sum);
        }
        let mut positive = self.less(None, id) == Some(true);
        match graph.term(id) {
            Symbolic::Binary(op @ (BinOp::AddR | BinOp::SubR), [x, y]) => {
                positive |= op == BinOp::SubR && self.less(Some(y), x) == Some(true);
                // What was taken last comes first in `open`.
                let y = self.amount(y);
                sum = Sum::clone(&self.amount(x));
                let factor = if op == BinOp::SubR { -&one } else { one };
                self.add(&mut sum, &always, &y, &factor);
            }
            Symbolic::Binary(BinOp::MulR, [x, y]) if let Some(product) = self.product(x, y) => {
                sum = product;
            }
            Symbolic::Binary(BinOp::DivR, [x, k])
                if let Some(k) = known_real(graph, k)
                    && !k.is_zero() =>
            {
                let x = self.amount(x);
                self.add(&mut sum, &always, &x, &k.recip());
            }
            Symbolic::Ite(parts) => {
                let both;
                (sum, both) = self.choice(parts);
                positive |= both;
            }
            _ => {
                let class = graph.find(id);
                self.put(&mut sum, always, Unit::Amount(class), one);
                // Its sign can be read off another member, which can refer back to it.
                self.amounts.insert(id, Rc::new(sum.clone()));
                if let Some(positive) = self.sign(class) {
                    self.signs.insert(class, positive);
                }
            }
        }
        if positive
            && self.decide(&sum, true).is_none()
            && let Some(mut most) = self.least(&sum, true)
        {
            most.values_mut().for_each(|k| *k = -&*k);
            self.positive.push((sum.clone(), most));
        }
        let sum = Rc::new(sum);
        self.amounts.insert(id, Rc::clone(&sum));
        sum
    }

    /// `x * y` where one of them is a number, or a number for each condition, as where a share
    /// is taken of what a predicate needs under some conditions.
    fn product(&mut self, x: Id, y: Id) -> Option<Sum> {
        let (x, y) = (self.amount(x), self.amount(y));
        let is_number = |x: &Sum| x.keys().all(|(_, unit)| *unit == Unit::One);
        let (number, amount) = match (is_number(&x), is_number(&y)) {
            (true, _) => (x, y),
            (_, true) => (y, x),
            _ => return None,
        };
        let mut product = Sum::new();
        for ((conds, _), k) in number.iter() {
            self.add(&mut product, conds, &amount, k);
        }
        Some(product)
    }

    /// Whether an amount without structure is positive, if it is not negative.
    fn sign(&mut self, id: Id) -> Option<bool> {
        if self.less(None, id) == Some(true) {
            return Some(true);
        }
        for node in self.graph.members(id) {
            if let Node::Bin(BinOp::MulR, factors) = node {
                let factors = factors.map(|factor| self.amount(factor));
                let all = |strict| factors.iter().all(|x| self.decide(x, strict) == Some(true));
                if all(false) {
                    return Some(all(true));
                }
            }
        }
        let zero = zero(self.graph)?;
        (self.less(Some(id), zero) == Some(false)).then_some(false)
    }

    /// `c ? t : e`, as one side and what the other has more where it is taken, and whether
    /// both are positive.
    fn choice(&mut self, [c, t, e]: [Id; 3]) -> (Sum, bool) {
        let (yes, no) = (self.conds(c, true), self.conds(c, false));
        let (Some(yes), Some(no)) = (&yes, &no) else {
            let side = self.amount(if yes.is_some() { t } else { e });
            return (Sum::clone(&side), false);
        };
        let positive = [e, t]
            .iter()
            .all(|&side| self.is_positive(side) == Some(true));
        let (t, e) = (self.amount(t), self.amount(e));
        // The condition is the side that is a conjunction, or else that of the longer
        // amount: the difference repeats the other one.
        // But a sum that counts where the conjunction fails, and else nothing, stays whole.
        let whole = |nothing: &Sum, sum: &Sum| {
            let plain = |(conds, _): &(Conds, Unit)| conds.is_empty();
            nothing.is_empty() && (sum.len() > 1 || !sum.keys().all(plain))
        };
        let taken = match (yes.len(), no.len()) {
            (1, 1) => t.len() >= e.len(),
            (_, 1) => !whole(&t, &e),
            _ => whole(&e, &t),
        };
        let (cond, more, sum) = if taken { (yes, t, e) } else { (no, e, t) };
        let (mut more, one) = (Sum::clone(&more), Number::one());
        self.add(&mut more, &Conds::new(), &sum, &-&one);
        let mut sum = Sum::clone(&sum);
        self.add(&mut sum, cond, &more, &one);
        (sum, positive)
    }

    fn truth(&self, id: Id) -> Option<bool> {
        let known = |class: Id| {
            let assumed = |(case, holds): &Case| match (&case[..], holds) {
                (&[(id, known)], _) if id == class => Some(known == *holds),
                _ => None,
            };
            let on_path = |&(id, holds): &Lit| {
                (self.graph.find(id) == class).then_some(holds == Polarity::Positive)
            };
            (self.graph.truth(class))
                .or_else(|| self.cases.iter().find_map(assumed))
                .or_else(|| self.path.iter().find_map(on_path))
        };
        // `p >= none` is known as the negation of `p < none`.
        known(self.graph.find(id)).or_else(|| {
            let not = Symbolic::Ite([id, FALSE, TRUE]);
            known(self.graph.lookup(&not)?).map(|holds| !holds)
        })
    }

    /// Whether `x < y`, or `0 < y`, if that is known.
    fn less(&self, x: Option<Id>, y: Id) -> Option<bool> {
        self.truth(less_term(self.graph, x, y)?)
    }

    /// The conditions that together say that `id` is `want`. `None`: it cannot be. What is
    /// no conjunction is one condition.
    fn conds(&mut self, id: Id, want: bool) -> Option<Conds> {
        let class = self.graph.find(id);
        if let Some(known) = self.truth(id) {
            return (known == want).then(Conds::new);
        }
        if let Some(conds) = self.conds.get(&(class, want)) {
            return conds.clone();
        }
        let itself = Some(vec![(class, want)]);
        self.conds.insert((class, want), itself.clone());
        let conds = if let Symbolic::Ite([c, t, e]) = self.graph.term(id) {
            let (holds, side) = match (self.truth(c), self.truth(t), self.truth(e)) {
                (Some(true), ..) => (true, t),
                (Some(false), ..) => (false, e),
                (_, _, Some(e)) if e != want => (true, t),
                (_, Some(t), _) if t != want => (false, e),
                _ => {
                    // The cases are those of the conditions in it.
                    for id in [c, t, e] {
                        self.conds(id, true);
                    }
                    if !want {
                        self.conds(id, true);
                    }
                    return itself;
                }
            };
            let (c, side) = (self.conds(c, holds), self.conds(side, want));
            let both = self.both(&c?, &side?);
            let term = both.iter().filter(|conds| conds.len() > 1);
            self.terms
                .extend(term.map(|conds| (conds.clone(), (class, want))));
            both
        } else if let Symbolic::Binary(BinOp::LtR, [x, y]) = self.graph.term(id) {
            let (mut left, x) = (Sum::clone(&self.amount(y)), self.amount(x));
            self.add(&mut left, &Conds::new(), &x, &-&Number::one());
            match self.decide(&left, true) {
                Some(known) => (known == want).then(Conds::new),
                None => {
                    self.open.push(class);
                    itself
                }
            }
        } else {
            self.open.push(class);
            itself
        };
        let inside = conds.iter().flatten().map(|&(id, _)| id);
        self.relate(inside.chain([class]).collect::<Vec<_>>());
        self.conds.insert((class, want), conds.clone());
        conds
    }
}

/// The condition that stands for all that `id` has to do with ([`Reader::related`]).
fn root(related: &HashMap<Id, Id>, mut id: Id) -> Id {
    while let Some(&next) = related.get(&id) {
        id = next;
    }
    id
}

/// The term `x < y`, or `0 < y`.
fn less_term(graph: &EGraph, x: Option<Id>, y: Id) -> Option<Id> {
    let x = x.or_else(|| zero(graph))?;
    graph.lookup(&Symbolic::Binary(BinOp::LtR, [x, y]))
}

fn zero(graph: &EGraph) -> Option<Id> {
    graph.lookup(&Symbolic::Lit(Literal::Real(num::Zero::zero())))
}

/// Literals that together say these cases.
fn literals(graph: &mut EGraph, cases: &[Case]) -> Conds {
    let mut literals = Conds::new();
    for (conds, holds) in cases {
        if *holds {
            literals.extend(conds);
            continue;
        }
        // In both orders, since the e-graph does not reorder a conjunction.
        let mut order = conds.clone();
        for _ in 0..2 {
            order.reverse();
            let all = order.iter().fold(TRUE, |all, &(id, want)| {
                let sides = if want {
                    [id, all, FALSE]
                } else {
                    [id, FALSE, all]
                };
                graph.add(Symbolic::Ite(sides))
            });
            literals.push((all, false));
        }
    }
    literals
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::test_support::{fresh_ctx, real};

    /// One reader answers all pairs. What it assumes for the first, that neither `a && b` nor
    /// `a && d` holds, says nothing about the second: `few` is up to 3/4 there, and not 1/2.
    #[test]
    fn what_one_question_assumes_is_not_kept_for_the_next() {
        let interner = lasso::Rodeo::new();
        let mut ctx = fresh_ctx(&interner);
        let ctx = &mut ctx;
        let [a, b, d, g, h] = [0, 1, 2, 3, 4].map(|i| ctx.add(Symbolic::Fresh(i)));
        let (nothing, no) = (real(ctx, 0, 1), expr!(ctx, false));
        let [half, quarter] = [2, 4].map(|n| real(ctx, 1, n));
        let both = expr!(ctx, if {a} then {b} else {no});
        let few = expr!(ctx, (if {both} then {half} else {nothing}) + r (if {d} then {quarter} else {nothing}));
        let [here, there] = [a, g].map(|at| expr!(ctx, if {at} then {few} else {nothing}));
        let (little, most, all) = (real(ctx, 1, 8), real(ctx, 5, 8), real(ctx, 1, 1));
        let other = expr!(ctx, {most} + r (if {h} then {all} else {nothing}));
        let pairs = [[little, here], [there, other]];
        let says = compare_each(&ctx.egraph, BinOp::LtR, &pairs);
        assert!(!matches!(says[1], Says::Side(Side::Known(_))));
    }
}
