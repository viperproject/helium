//! Functions: instantiating what is stated about a function at its calls.
//!
//! What a function says is a few quantifiers over its parameters
//! (`declaration::function_axioms`): its definition, its postcondition and, if it
//! is recursive, that it equals its limited twin. Each is triggered by the call (the
//! postcondition of a recursive function by its twin's), the first two together with the call's **precondition token** `f%pre(args)`,
//! which is made with the call and assumed under the path condition of the call. The
//! definition of an [`opaque`](crate::vmir::Function::opaque) function waits for
//! `f%open(args)` instead, which only the open calls make.
//!
//! They are always true, so they need no term of their own, and which there are
//! is data, in the table `Axiom`:
//!
//! ```text
//! axiom(f, token, rid), app(f, tys, args) = x, app(token, args) = y
//!     => build the instance of rid at args
//! ```
//!
//! So a function costs a row, not a rule. Semi-naive evaluation finds each call
//! once, whichever of the three rows comes last.
//!
//! The functions that the verifier itself makes up for the heap are defined by quantifiers
//! with other triggers than the function's application. Such a quantifier is a term like one
//! of the program, and the table `Definition` says where it is needed
//! ([`install_definition`]).

use std::sync::Arc;

use egglog_bridge::EGraph as Db;
use egglog_core_relations::ExternalFunctionId;

use super::applied;
use super::quantifier::instantiate_axiom;
use crate::verify::egraph::generation::GenerationId;
use crate::verify::egraph::symbols::{Head, HeadId, TysId};
use crate::verify::egraph::{EGraph, Id, Phase, Table, Term, action};
use crate::verify::lang::{FuncId, RecipeId};
use crate::verify::rewrite::{PreparedTerm, PreparedTrigger};

#[derive(Clone, Copy)]
pub(crate) struct Actions {
    /// `(axiom, generation, args..)`, where `generation` is the call's own (its
    /// `Table::Depth` row): what an instance builds is as deep as the call.
    instantiate: ExternalFunctionId,
    /// `(quantifier)`.
    define: ExternalFunctionId,
}

impl Actions {
    pub(crate) fn register(db: &mut Db) -> Self {
        Self {
            instantiate: action(db, |act, args| {
                let [rid, generation, args @ ..] = args else {
                    unreachable!()
                };
                let (rid, generation) = (RecipeId(rid.index()), GenerationId(generation.0));
                instantiate_axiom(&mut act.builder(), rid, args, generation);
            }),
            define: action(db, |act, args| {
                let [quantifier] = args else { unreachable!() };
                let mut b = act.builder();
                // Of no generation: it is as true as an axiom, however deep the term is.
                let head = HeadId(quantifier.0);
                let quantifier = b.host.app(&b.rows, head, TysId::NONE, &[]);
                b.assume(quantifier);
            }),
        }
    }
}

/// The rules for functions of `n` parameters.
pub(super) fn install_arity(g: &mut EGraph, n: usize) {
    let prims = g.prims();
    let (instantiate, define) = (prims.function.instantiate, prims.function.define);
    g.rule(Phase::Instantiate, "function-axiom", |r| {
        let [first, last, axiom, tys] = r.symbols();
        let args: Vec<Term> = (0..n).map(|_| r.class()).collect();
        let stated = r.sym(0);
        r.row(
            Table::Axiom,
            &[first.clone(), last.clone(), axiom.clone(), stated],
        );
        let app = |head: Term, tys: Term| {
            let mut row = vec![head, tys];
            row.extend_from_slice(&args);
            row
        };
        let generation = applied(r, app(first, tys), None);
        let mut token = app(last, r.sym(TysId::NONE.0));
        token.push(r.class());
        r.row(Table::App(n), &token);
        let mut row = vec![axiom, generation];
        row.extend(args);
        r.run(instantiate, &row);
    });
    g.rule(Phase::Instantiate, "function-definition", |r| {
        let [f, quantifier, tys] = r.symbols();
        r.row(Table::Definition, &[f.clone(), quantifier.clone()]);
        let mut call = vec![f, tys];
        call.extend((0..=n).map(|_| r.class()));
        r.row(Table::App(n), &call);
        r.run(define, &[quantifier]);
    });
}

/// State the axiom `rid` about a function: a quantifier that captures nothing and has one
/// trigger, of one or two applications to all its binders in order.
pub(crate) fn install_function_axiom(g: &mut EGraph, rid: RecipeId) {
    let symbols = Arc::clone(g.symbols());
    let compiled = symbols.recipe(rid);
    let recipe = &compiled.source;
    let head = |t: &PreparedTrigger| match &t.term {
        PreparedTerm::App { head, .. } => Id(symbols.head(head.parts().0).0),
        _ => panic!("only an application can be a trigger"),
    };
    let (first, last) = match &recipe.groups[..] {
        // A row has two heads: without a token, the call is matched twice.
        [trigger] => match &trigger[..] {
            [only] => (head(only), head(only)),
            [first, last] => (head(first), head(last)),
            _ => panic!("the trigger of an axiom about a function has one or two terms"),
        },
        _ => panic!("an axiom about a function has one trigger"),
    };
    g.ensure_arity(recipe.bound.len());
    g.insert(Table::Axiom, &[first, last, Id(rid.0 as u32), Id(0)]);
}

/// Let `quantifier`, which has no captures and holds on every path, define `f` or say what
/// is known of it: it is stated in every graph that has an application of `f`, whatever built
/// that term, and in no other.
pub(crate) fn install_definition(g: &mut EGraph, f: FuncId, quantifier: RecipeId) {
    let symbols = g.symbols();
    let row = [Head::Func(f), Head::Forall(quantifier)].map(|h| Id(symbols.head(h).0));
    g.insert(Table::Definition, &row);
}
