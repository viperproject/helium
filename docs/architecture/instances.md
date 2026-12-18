[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# Quantifiers and functions

A match tells Helium **which terms to build**. The implication it records
says **when those terms justify a fact**. This distinction applies both to
a quantified formula in the graph and to a function whose precondition is
true only on some paths.

[Trigger queries](#from-a-trigger-to-a-query) · [Deferred matches](#deferred-matches) · [Functions](#function-applications) · [Recipes](#recipe-replay) · [Contracts](#contract-invariants)

## From a trigger to a query

Take the [unproven quantifier test](../../src/verify/egraph/tests.rs#L586).
Write `Q` for `∀x: Int. {f(x)} g(x)`, with Boolean body `g(x)`.
Suppose `f(a)` and `Q` are present, but nobody has assumed `Q`.

```mermaid
flowchart TD
    q["Quantifier application Q"] --> match["egglog query binds x to the class of a"]
    f["Trigger application f(a)"] --> match
    match --> inst["Build g(a) and assert Q ⇒ g(a)"]
    inst --> wait["g(a) can still be unknown"]
    wait -- "later assume Q" --> fold["Fold ite(true, g(a), true)"]
    fold --> done["g(a) is true"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class inst state
```

1. [Preparation](../../src/verify/quant.rs#L751) turns the body into a
   recipe. When a [quantifier application](../../src/verify/egraph/host.rs#L619)
   first identifies a recipe, [flush](../../src/verify/egraph/mod.rs#L538)
   installs its query rules.
2. [Compilation](../../src/verify/rewrite/quantifier.rs#L241) produces a
   rule for each [covering group](../../src/verify/rewrite/quantifier.rs#L256). Within a group, the quantifier application
   and the trigger atoms must match together. Repeated variables connect
   columns of the [application tables](egraph.md#what-a-row-means).
   A true or false trigger constrains the output class. Generic triggers
   use [`match_types`](../../src/verify/rewrite/quantifier.rs#L292).
3. Given a usable binding, [instantiation](../../src/verify/rewrite/quantifier.rs#L400)
   asserts `ite(Q, g(a), true)`. This implication already holds when
   `Q` is false. If `Q` later becomes true, [folding](../../src/verify/rewrite/structural.rs#L299)
   relates the body to the true class without requiring another match.

The front end’s [coverage check](front-end.md#pure-forall-triggers)
applies to pure source quantifiers. The same machinery can receive
triggers generated in translation.

## Deferred matches

A match may arrive too early. For [built-in collection axioms](../../src/verify/quant.rs#L60),
a separate [guard probe](../../src/verify/rewrite/quantifier.rs#L526)
can inspect existing terms without constructing them, and a binding can
be too deep to instantiate. The proposed generation is one more than
the deepest matched class. A later union can change either answer
without creating a new trigger tuple.

[`Waiting`](../../src/verify/rewrite/quantifier.rs#L476) keeps those
matches. [Retry](../../src/verify/egraph/mod.rs#L697) is part of saturation.
The [dependency check](../../src/verify/rewrite/quantifier.rs#L414) looks for
changes to roots or values that the probe read, changes to term or union
counts after a missing lookup, or a decrease in the relevant generation.

| Shortcut | What it avoids | Consequence |
|---|---|---|
| [Generation bound](../../src/verify/rewrite/quantifier.rs#L346) | Building an instance past [generation 16](../../src/verify/rewrite/mod.rs#L45) | A valid proof may remain out of reach. |
| [Instance key](../../src/verify/rewrite/quantifier.rs#L364) | Replaying a recipe with the same type arguments and root bindings | A later union can change the key and repeat the work. |
| [Deferred retry](../../src/verify/rewrite/quantifier.rs#L445) | Rechecking every waiting binding after every step | A new kind of guard read needs a matching invalidation condition. |

## Function applications

The [driver](driver.md#what-a-caller-gets) publishes a definition once.
[`PublishedDef::publish`](../../src/verify/rewrite/function.rs#L126) compiles
it into [shared definition storage](../../src/verify/egraph/symbols.rs#L504).
[Unit setup](../../src/verify/declaration.rs#L2050) installs rows identifying
which definitions this graph may use. [Rules per arity](../../src/verify/rewrite/function.rs#L197)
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

[`prepare_body`](../../src/verify/declaration.rs#L2314) drops the path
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

[The instance](../../src/verify/rewrite/quantifier.rs#L400) must remain
conditional on the quantifier even for a perfect trigger match. The
[unproven quantifier test](../../src/verify/egraph/tests.rs#L586) checks
the result before and after assuming the quantifier.

#### `EXACT-INSTANCE-KEYS`

[One-time keys](../../src/verify/egraph/host.rs#L134) compare all words.
[Function actions](../../src/verify/rewrite/function.rs#L145) distinguish
unfolding from postconditions. [Quantifier actions](../../src/verify/rewrite/quantifier.rs#L364)
include the recipe identity. See the [key comparison test](../../src/verify/egraph/tests.rs#L208).

#### `GENERATION-FOLLOWS-CLASSES`

[Minting](../../src/verify/egraph/host.rs#L444) takes account of both
children and the instance being built. A [union](../../src/verify/egraph/host.rs#L413)
keeps the shallower generation. A binding that was too deep can thus become
eligible for retry.

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · **Instances**
