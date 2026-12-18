[Map](README.md) · [Worked example](walkthrough.md) · **Boundaries** · [Invariants](invariants.md)

# Module boundaries

The [pipeline](README.md#from-source-to-a-proof) shows execution order.
This page asks **who must change together?** A contract belongs to both
sides of an interface. For an internal invariant the implementation should
be able to provide the guarantee on its own. These are logical boundaries.
Several share a Rust type or reach into one another’s state.

[Interfaces](#find-a-boundary) · [Dependencies](#who-calls-whom) · [Leaks](#where-the-boundaries-leak) · [Change guide](#where-to-start-a-change)

## Find a boundary

| Owner | Interface and decision | Consumer’s obligation |
|---|---|---|
| [Front end](front-end.md#front-end) | Parse, filter and typecheck declarations. Return the typed tree or named errors. | [Pipeline retries](front-end.md#retry-progress) need names that identify removable units. |
| [Translation](translate-vmir.md#translation) | Emit blocks, instructions, contracts and guards. | The walker supplies the [ambient guards](translate-vmir.md#pc-is-delta) of each phase. |
| [VMIR analysis](translate-vmir.md#vmir-analysis) | Return dependency groups and check permission temporaries. | The driver must preserve [dependency order](translate-vmir.md#scc-dependency-first). |
| [Driver](driver.md#driver) | Select groups, skip dependents and publish successful definitions. | Distinguish [shared postconditions](driver.md#recursive-batches) from the definitions available to later groups. |
| [Unit walker](driver.md#unit-walker) | Turn instructions into bindings, ownership changes and guarded proof requests. | Heap and prover operations must respect the requested scope. |
| [Registry and certificates](driver.md#registry-and-certificates) | Allocate symbols and describe how to rebuild terms. | Replay in the receiving graph using its own IDs. |
| [Heap](heap.md#symbolic-heap) | Resolve aliases, account for shares, preserve agreement and join paths. | Establish [region](heap.md#region-relative) and [amount](heap.md#amounts-non-negative) obligations. |
| [Prover](prover.md#prover-and-scratch) | Decide how far to search for a guarded goal. | A failed probe requires a [safe fallback](prover.md#prover-false-conservative). |
| [E-graph](egraph.md) | Build and equate terms, maintain tables and run rules. | [Rebuild](egraph.md#rebuild-after-batch) before depending on implied equalities. |
| [Instance builders](instances.md) | Compile queries and construct conditional facts. | Preserve [function tokens](instances.md#function-axioms-token-gated) and [quantifier gates](instances.md#forall-instances-gated). |
| [Z3 translator](prover.md#z3) | Translate live facts and check the negated goal under assumptions. | Provide the full guards and [isolate temporary state](prover.md#throwaway-ids-dont-leak). |

## Who calls whom

Arrows point from a user to a provider. Dashed edges highlight dependencies
that make a split harder. For example, a recipe can reach the graph without
going through the context, while the context owns the block scratch.

```mermaid
flowchart TD
    d["Driver"] --> w["Unit walker"]
    w --> reg["Registry and definitions"]
    w --> h["Heap"]
    h -. "evaluate and frame" .-> w
    w --> p["Verification context"]
    h --> p
    w -. "recipe replay" .-> g["E-graph"]
    p --> g
    p --> z["Z3 translator"]
    z -. "terms and absorbed IDs" .-> g
    g --> r["Rules and actions"]
    r -. "construct terms" .-> host["Host"]
    g --> host
```

## Where the boundaries leak

### Recipe writes and block scratch

[Context additions](../../src/verify/context/mod.rs#L519) and
[unions](../../src/verify/context/mod.rs#L247) update a live scratch.
[Resource grafting](../../src/verify/declaration.rs#L742) can instead
[build directly](../../src/verify/cert.rs#L163) into the live graph.
Two consequences need separate treatment.

- **Saturation tracking is local now.** [`EGraph`](egraph.md#settled-only-after-closure)
  sees pending changes even for a direct write. A caller no longer has
  to clear a context flag. A goal stop cannot masquerade as saturation.
- **Scratch propagation still crosses the boundary.** [Import](../../src/verify/context/scratch.rs#L163)
  can recover a missing term. It does not replay the [token implications](../../src/verify/rewrite/recipe.rs#L376)
  or [collection equality union](../../src/verify/rewrite/recipe.rs#L307)
  made during a build. An already active scratch can thus miss facts that
  a fresh clone would see. The possible consequence is a lost proof.

A narrow interface for recipe replay could return its new facts or route
them through the context. Compare a graft before scratch creation with the
same graft after creation. Both should make the same token usable.

### Graph lifetime and memo lifetime

An [instance key](instances.md#exact-instance-keys) travels with its graph.
The [optional implication memo](prover.md#open-questions) lives in the
context instead. It can survive a temporary graph switch and encounter a
reused ID. This is the higher-risk case because a hit supplies a positive
answer. The [solver failure cache](../../src/verify/context/prove.rs#L727)
has the opposite effect. Its key omits effort, so a hit may prevent a
stronger attempt.

### The heap reaches into evaluation and proof policy

[Quantified permissions](../../src/verify/heap/quantified_permissions.rs#L40)
use expression evaluation and snapshot framing. In the other direction,
the walker uses [exports beyond the heap interface](../../src/verify/heap/mod.rs#L14)
for snapshots and reads. A change to the shape of a footprint must also
consider the [checks reused from certificates](heap.md#injectivity-before-inverse).

[Alias lookup](../../src/verify/heap/algebra/lookup.rs#L95) can clone a
graph and assume path literals itself. [Another lookup](../../src/verify/heap/algebra/lookup.rs#L136)
tests the cube to choose between [scratch](../../src/verify/context/prove.rs#L856)
and a [separate probe](../../src/verify/heap/algebra/lookup.rs#L143).
A path-scoped alias query on the prover would put that choice in one place.

### The registry also controls initial proof state

[`FuncRegistry`](../../src/verify/func_registry.rs#L172) holds the axiom base.
[Unit setup](../../src/verify/declaration.rs#L1901) chooses when to create
it and the [context](../../src/verify/context/mod.rs#L229) clones it.
The first [symbol interner](../../src/verify/func_registry.rs#L627)
captures roles. Make the end of ADT registration explicit if splitting
symbol allocation from proof state.

### Matching depends on more than rows

When adding a Rust action, ask what could make a rejected match useful
later. If the change affects a query row, egglog can report the match again.
That is how [a shallower term](instances.md#generation-follows-terms) can
bring a match within the generation bound.

A collection guard can also read host state outside the query. The guard probe
records [which inputs to recheck](instances.md#deferred-matches) when the guard fails.
For another example of how to decide which mechanism is needed, see the
[row changes used by contra-congruence](../../src/verify/rewrite/structural.rs#L573).

[Definition rows](../../src/verify/egraph/tables.rs#L158) keep their old
output on collision. Should [installation](../../src/verify/rewrite/function.rs#L243)
assert that a second definition for the same key agrees with the first?
That would catch a publication error at the boundary.

### The unit of failure varies

During [front-end retries](front-end.md#retry-progress) an error with a
usable name can remove one unit and its dependents. A [mixed cycle](../../src/vmir/analyze.rs#L92)
instead aborts analysis of the whole file. Inside verification, a
[recursive group](driver.md#recursive-batches) prepares its postconditions
once and shares them across all member checks. The driver still exports
successes individually. As the [partial failure example](driver.md#open-questions)
shows, a later unit can therefore rely indirectly on a failed member’s
postcondition.

## Where to start a change

| Change | Check both sides |
|---|---|
| Add a term constructor | [Host allocation and canonicalization](egraph.md#what-an-id-means), [row schema](egraph.md#what-a-row-means), [Z3 translation](prover.md#z3) and [scratch import](prover.md#import-raw-ids). |
| Add a rule | [Phase and termination](egraph.md#which-rules-run), [host reads](#matching-depends-on-more-than-rows) and [rule configuration](../../src/config.rs#L167). |
| Change trigger inference | [Source coverage](front-end.md#pure-forall-triggers), [compiled joins](instances.md#from-a-trigger-to-a-query) and [deferred matches](instances.md#deferred-matches). |
| Change block guards | [Join versus body](translate-vmir.md#which-guards-apply-to-an-instruction), [heap regions](heap.md#region-relative) and [exported facts](prover.md#cube-guarded-export). |
| Change calls | [VMIR resources](translate-vmir.md#the-shape-of-vmir), [old state](walkthrough.md#two-snapshots), [recursive batches](driver.md#recursive-batches) and [token gating](instances.md#function-applications). |

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
