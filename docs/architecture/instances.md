[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# Quantifiers and functions

A match tells Helium **which terms to build**. The implication it records
says **when those terms justify a fact**. This distinction applies both to
a quantified formula in the graph and to a function whose precondition is
true only on some paths.

[Trigger queries](#from-a-trigger-to-a-query) · [Deferred matches](#deferred-matches) · [Functions](#function-applications) · [Recipes](#recipe-replay) · [Contracts](#contract-invariants)

## From a trigger to a query

Take the [unproven quantifier test](../../src/verify/egraph/tests.rs#L587).
Write `Q` for `∀x: Int. {f(x)} g(x)`, with Boolean body `g(x)`.
Suppose `f(a)` and `Q` are present and the [generation bound](#deferred-matches)
allows the instance. Nobody has assumed `Q`.

```mermaid
flowchart TD
    q["Depth row for Q"] --> match["egglog binds x to the class of a"]
    f["Depth row for f(a)"] --> match
    match --> lookup["Check generation and look up Q in App"]
    lookup --> inst["Build g(a) and assert Q ⇒ g(a)"]
    inst --> wait["g(a) can still be unknown"]
    wait -- "later assume Q" --> fold["Fold ite(true, g(a), true)"]
    fold --> done["g(a) is true"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class inst state
```

1. [Preparation](../../src/verify/quant.rs#L751) turns the body into a
   recipe. When a [quantifier application](../../src/verify/egraph/host.rs#L624)
   first identifies a recipe, [flush](../../src/verify/egraph/mod.rs#L541)
   installs its query rules.
2. [Compilation](../../src/verify/rewrite/quantifier.rs#L280) produces a
   rule for each [covering group](../../src/verify/rewrite/quantifier.rs#L295).
   The query joins [`Depth` rows](egraph.md#what-a-row-means) for the
   [quantifier itself](../../src/verify/rewrite/quantifier.rs#L306) and
   [each trigger application](../../src/verify/rewrite/quantifier.rs#L256).
   Here the key for `f(a)` already binds `x`. Neither row needs an output
   class in this query.
3. The [action](../../src/verify/rewrite/quantifier.rs#L169) looks up the
   class of `Q` in `App`. [Instantiation](../../src/verify/rewrite/quantifier.rs#L425)
   asserts `ite(Q, g(a), true)`. If `Q` later becomes true,
   [folding](../../src/verify/rewrite/structural.rs#L299) relates the body
   to the true class without requiring another match.

A [nested application](../../src/verify/rewrite/quantifier.rs#L256) also
needs its `App` row to connect its result class to the parent’s argument.
A [true or false trigger](../../src/verify/rewrite/quantifier.rs#L315)
also joins `App` to constrain the result class directly. Generic triggers use
[`match_types`](../../src/verify/rewrite/quantifier.rs#L330).

The front end’s [coverage check](front-end.md#pure-forall-triggers)
applies to pure source quantifiers. The same machinery can receive
triggers generated in translation.

## Deferred matches

**A match exceeds the generation bound.** Its proposed generation is
[one plus the largest depth](../../src/verify/rewrite/quantifier.rs#L160)
among the quantifier application and all matched trigger applications.
[Literal and wildcard positions](../../src/verify/rewrite/quantifier.rs#L207)
add no depth of their own. Above the bound the action returns immediately.
A lower minimum in a [`Depth` row](#generation-follows-terms) lets egglog
find the match again. [`inst_deferred`](../../src/verify/stats.rs#L107)
counts each encounter above the bound, so it can count the same match twice.

**A collection guard fails.** A [built-in collection axiom](../../src/verify/quant.rs#L60)
can depend on facts outside the trigger. The [probe](../../src/verify/rewrite/quantifier.rs#L531)
reads existing terms without building new ones. It records dependencies
in an explicit [`GuardReads`](../../src/verify/rewrite/quantifier.rs#L432)
passed through the check. On failure [`guard_holds`](../../src/verify/rewrite/quantifier.rs#L610)
returns those reads. Only guard failures enter [`Waiting`](../../src/verify/rewrite/quantifier.rs#L468).

After an [instantiation pass](../../src/verify/egraph/mod.rs#L706), Helium
[checks for changes](../../src/verify/rewrite/quantifier.rs#L455) to the
roots and values consulted, and to term or union counts after a missing
lookup. A [repeated guard failure](../../src/verify/rewrite/quantifier.rs#L494)
keeps the smaller generation and the latest reads. Each [graph copy](../../src/verify/egraph/tests.rs#L891)
can satisfy the guard independently.

| Shortcut | What it avoids | Consequence |
|---|---|---|
| [Generation bound](../../src/verify/rewrite/quantifier.rs#L163) | Building an instance above [generation 16](../../src/verify/rewrite/mod.rs#L46) | The match is discarded before memo lookup. A lower depth row can make it eligible again. |
| [Instance key](../../src/verify/rewrite/quantifier.rs#L386) | Replaying the same recipe for the same types and roots of captures and binders | A lower depth alone preserves the key. A union that changes a root may cause replay. |
| [Guard retry](../../src/verify/rewrite/quantifier.rs#L508) | Repeating a probe whose inputs are unchanged | Each new kind of guard read needs a matching change check. |

## Function applications

[`PublishedDef::publish`](../../src/verify/rewrite/function.rs#L126)
compiles a definition into [shared storage](../../src/verify/egraph/symbols.rs#L504).
[Unit setup](../../src/verify/declaration.rs#L2079) installs rows for
definitions exported by earlier groups. A [recursive batch](driver.md#recursive-batches)
also prepares postconditions once for the group and installs them in each
body’s graph before any results are exported. [Rules per arity](../../src/verify/rewrite/function.rs#L197)
join those rows with application rows.

| Input | Consequence |
|---|---|
| `Unfold`, `f(args)` and a matching `f%pre(args)` term | [Build the body](../../src/verify/rewrite/function.rs#L80) and state `f%pre(args) ⇒ f(args) = body`. Nested call tokens also keep their guards. |
| `Post` with the application and token | [State the postcondition](../../src/verify/rewrite/function.rs#L104) under the token. This path also works for limited calls. |
| `Twin` and a matching call | [Relate the full and limited results](../../src/verify/rewrite/function.rs#L224) unconditionally. The limited symbol has no body to unfold. |

**Presence and truth are different.** The [join](../../src/verify/rewrite/function.rs#L205)
can see an application of the token before it is known to be true.
Its presence permits construction. Its truth permits use of the resulting
equality or postcondition. The [evaluator](../../src/verify/eval.rs#L916)
handles tokens for published functions and members of the current group.

## Recipe replay

[A body](../../src/verify/rewrite/recipe.rs#L275) builds terms with
substituted arguments. The way facts are released depends on its caller.

- A [resource graft](../../src/verify/cert.rs#L163) compiles the body at
  the use site and [releases tokens](../../src/verify/rewrite/recipe.rs#L361)
  under the supplied cube and their local guards. See the
  [scratch mirror issue](modules.md#recipe-writes-and-block-scratch).
- A quantifier or function action supplies a gate for
  [nested tokens](../../src/verify/rewrite/recipe.rs#L329).
  The [post builder](../../src/verify/rewrite/function.rs#L104) builds
  without an inner gate and guards the resulting fact. This depends on
  what the [certificate builder](../../src/verify/cert.rs#L346) can record.

## Invariants

### Contract invariants

#### `FUNCTION-AXIOMS-TOKEN-GATED`

The evaluator and [function rules](../../src/verify/rewrite/function.rs#L80)
must agree on the token for the argument tuple. Body equality and post
facts require the token. The twin link is independent of it.

#### `NO-ASSUME-IN-QUANTIFIER-BODY`

[`prepare_body`](../../src/verify/declaration.rs#L2315) drops the path
condition of an `Assume`. [Replay](../../src/verify/rewrite/recipe.rs#L315)
would assert it even without the enclosing gate. The current producer
paths exclude that case.

- [`lower_forall`](../../src/translate/pure_exp.rs#L1116) lowers the body
  in a fresh expression sink. [`emit_assume`](../../src/translate/sink.rs#L515)
  is used at [function entry](../../src/translate/pure_exp.rs#L1780) and in
  method lowering ([invariant](../../src/translate/decl/method.rs#L848),
  [statements](../../src/translate/decl/method.rs#L1112),
  [assumptions](../../src/translate/decl/method.rs#L1135),
  [later statement lowering](../../src/translate/decl/method.rs#L1197)).
- [Certificate recording](../../src/verify/cert.rs#L346) produces value and
  [quantifier](../../src/verify/cert.rs#L391) steps. The [evaluation arm](../../src/verify/eval.rs#L628)
  assumes the guarded fact without recording an `Assume` step.

The [Z3 path](../../src/verify/z3/mod.rs#L1171) would instead treat an
assumption as a hypothesis. Excluding this case is a producer guarantee. Rejecting such a step at preparation would
make the dependency explicit if translation grows new expression forms.

### Internal invariants

#### `FORALL-INSTANCES-GATED`

[The instance](../../src/verify/rewrite/quantifier.rs#L425) must remain
conditional on the quantifier even for a perfect trigger match. The
[unproven quantifier test](../../src/verify/egraph/tests.rs#L587) checks
the result before and after assuming the quantifier.

#### `EXACT-INSTANCE-KEYS`

[One-time keys](../../src/verify/egraph/host.rs#L135) compare all words.
[Function actions](../../src/verify/rewrite/function.rs#L145) distinguish
unfolding from postconditions. The [quantifier key](../../src/verify/rewrite/quantifier.rs#L386)
contains the recipe ID, matched types and current roots for captures and
binders. It excludes generation and the quantifier’s class. The action
[checks the memo](../../src/verify/rewrite/quantifier.rs#L389) before the guard
and [records the key](../../src/verify/rewrite/quantifier.rs#L403) only
after the guard passes. See the [key comparison test](../../src/verify/egraph/tests.rs#L208).

#### `GENERATION-FOLLOWS-TERMS`

Suppose a deep `f(a)` matches a trigger. Two kinds of equality have
different effects.

- [Equate `f(a)` with a shallow literal](../../src/verify/egraph/tests.rs#L691).
  This can lower the result class’s generation while leaving the depth of
  the matched application unchanged.
- [Equate `a` and `b` when a shallower `f(b)` exists](../../src/verify/egraph/tests.rs#L656).
  The application keys now coincide. Their [depth rows merge by minimum](../../src/verify/egraph/tables.rs#L156),
  so egglog can report the match again at a lower generation.

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · **Instances**
