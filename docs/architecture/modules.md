[← Architecture map](README.md) · [Invariant index](invariants.md) · [Where the boundaries leak](#where-the-boundaries-leak)

# Module boundaries

Use this page to decide where a change belongs. The [pipeline](README.md#the-pipeline)
shows what runs next. Here the question is **which code needs to know about
a decision?**

Each module summary separates **contract invariants**, which another module
must uphold or can rely on, from **internal invariants**, which the implementation
should be able to preserve on its own. The summaries group related Rust modules
by the decisions they make together. Signatures omit lifetimes and incidental
parameters. Follow the linked definitions for exact types.

## Find a boundary

| Module | Decision it owns | What crosses the boundary |
|---|---|---|
| [Front end](front-end.md#front-end) | Which declarations survive errors? | Typed program and rejected units |
| [Translation](translate-vmir.md#translation) | How do contracts, loops and branches become instructions? | VMIR declarations, blocks and guards |
| [VMIR analysis](translate-vmir.md#vmir-analysis) | What can run before what? | Dependency graph and ordered groups |
| [Driver](driver.md#driver) | Which units run, wait or get skipped? | Results and published definitions |
| [Unit walker](driver.md#unit-walker) | Which operation or proof does an instruction require? | Heap requests, guarded goals and recipes |
| [Registry and certificates](driver.md#registry-and-certificates) | What can one unit reuse from another? | Stable function IDs and definitions |
| [Symbolic heap](heap.md#symbolic-heap) | Which shares and values are available on this path? | Persistent heaps, values and proof obligations |
| [Prover and scratch](prover.md#prover-and-scratch) | What can be proved under these guards and within this effort? | Conservative answers and guarded facts |
| [Rewrite rules](rewrite-z3.md#rewrite-rules) | What follows from the graph’s current terms? | Matches, terms and equalities |
| [Z3 solver](rewrite-z3.md#z3-solver) | Can the live facts and path contradict the negated goal? | Solver results scoped to the query |

## Who calls whom

These are selected dependencies inside the verifier. An arrow points from
the user of an interface to its provider. **Dashed arrows** highlight
dependencies that complicate a split. They include both calls back into the
walker and access to state outside the normal update path.

```mermaid
flowchart TD
    driver["Driver"] --> walker["Unit walker<br/>declaration + eval"]
    driver --> reg["Registry and certificates"]
    walker --> heap["Symbolic heap"]
    heap -. "evaluate quantified body" .-> walker
    walker --> ctx["Prover and scratch"]
    heap --> ctx
    walker -. "recipe writes" .-> live[("Live graph")]
    ctx --> live
    ctx --> rw["Rewrite rules"]
    ctx --> z["Z3"]
    z -- "recipe types" --> rw
    reg -- "ADT rules" --> rw
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class live state
```

### How much code crosses these boundaries?

The source scan at `41d65f22` found dependencies in both directions.
Even a small reverse dependency can force two modules to change together.

| User → provider | Imported items | References | Example |
|---|---:|---:|---|
| Walker → heap | 16 | 114 | [Consume](../../src/verify/declaration.rs#L359) |
| Heap → walker | 11 | 23 | [Evaluate a quantified body](../../src/verify/heap/quantified_permissions.rs#L41) |
| Heap → context | 28 | 277 | [Probe for aliases](../../src/verify/heap/algebra/lookup.rs#L147) |
| Context → heap | 0 | 2 | [Heap-specific fields](../../src/verify/context/mod.rs#L71) |
| Walker → quantifiers | 4 | 27 | [Install quantifier rules](../../src/verify/declaration.rs#L1988) |
| Quantifiers → walker | 2 | 2 | [Prepare bodies and triggers](../../src/verify/quant.rs#L27) |
| Context → Z3 and origin tracking | 2 | 19 | [Submit a query](../../src/verify/context/prove.rs#L738) |
| Z3 and origin tracking → context | 2 | 44 | [Synchronize live facts](../../src/verify/z3/mod.rs#L378) |

<details>
<summary>How to interpret the counts</summary>

The scan excluded tests, comments and strings. It expanded grouped imports
and counted qualified paths and uses of imported names in code. References
include type names. A fully qualified path needs no import. Glob imports and
inferred method receivers can be missed. These numbers estimate static
coupling and say nothing about execution frequency.

The walker combines `declaration.rs` and `eval.rs`. Quantifiers include
`quant.rs` and `builtin_axioms/`. The Z3 group includes `origin.rs`.
Heap and context follow their directory boundaries.

</details>

## Where the boundaries leak

### Graph writes carry hidden obligations

A caller adding a term needs to know two things beyond how to add it.
The [fixpoint cache](prover.md#clean-invalidated-on-change) may now be
stale, and an existing [block scratch](prover.md#scratch-no-private-facts)
needs to see the change. The normal [context operations](../../src/verify/context/mod.rs#L290)
handle both. A [recipe build](../../src/verify/declaration.rs#L763) can
[write the graph directly](../../src/verify/rewrite/recipe.rs#L338).
A later reduction may then skip work. The scratch can [import missing
nodes](../../src/verify/context/scratch.rs#L40) on demand, but that does
not replay a missed [token union](../../src/verify/rewrite/recipe.rs#L229).
Either gap can cost a proof.

### Temporary graphs share ID-based state

A clone and the live graph can allocate the same numeric ID for different
terms. [The temporary graph scope](../../src/verify/context/prove.rs#L990)
restores several fields, but leaves `proven_imps` outside that restoration.
With `prover.oob_memo` enabled, a hit could therefore reuse a proof about a
different term. The option defaults to off. This is a
[potential soundness issue](prover.md#open-questions).

### The heap calls back into the walker

The [walker consumes permissions](../../src/verify/declaration.rs#L359),
but [quantified permissions](../../src/verify/heap/quantified_permissions.rs#L41)
also need expression evaluation and [snapshot framing](../../src/verify/heap/quantified_permissions.rs#L56).
Changing how a body gets evaluated can therefore affect a heap operation.
The cycle also explains why reading just the public heap operations misses
part of the interface.

### Proof policy extends into heap lookup

The [alias lookup](../../src/verify/heap/algebra/lookup.rs#L97) can clone
the graph, assume path literals, rebuild and run a probe. That leaves the
heap responsible for part of the same protocol as the [prover](prover.md#the-prover-ladder).
A change to scratch reuse needs to consider [this path](../../src/verify/heap/algebra/lookup.rs#L147)
as well.

### The context exposes shared state

The [context](../../src/verify/context/mod.rs#L40) exposes 15 of its 25
fields to the crate. The scan found 79 direct graph references in heap
code and 23 in the walker after removing comments. These include reads.
The risk depends on what each use does.

- The [walker installs rules](../../src/verify/declaration.rs#L2120)
  directly. The [cache check](../../src/verify/context/mod.rs#L280)
  must therefore account for the rule count.
- The context stores [`spread_fns` and `call_snaps`](../../src/verify/context/mod.rs#L71)
  for the heap.
- The [Z3 translator](../../src/verify/context/mod.rs#L151) also lives
  on the context. To sync facts it reads [egg’s union log](../../src/verify/z3/mod.rs#L435),
  so changing the graph representation also affects the backend.

### The registry stores the prover’s starting state

The registry assigns stable IDs, but it also [holds the axiom base](../../src/verify/func_registry.rs#L179).
The [walker](../../src/verify/declaration.rs#L1930) manages its lifetime and
the [context](../../src/verify/context/mod.rs#L245) knows how to clone it.
Understanding what a new unit inherits requires following all three.

### Recursive groups publish individual successes

The driver verifies siblings using each other’s postconditions. If one fails,
the others can still publish certificates. Callers of those siblings can run
even though one of the assumptions behind their proofs failed. The overall
run reports failure. The [open question](driver.md#open-questions) is whether
the group should also be the unit of publication.

## Possible target boundaries

These are design proposals. They describe changes to consider.

- **Start with graph writes.** Give one owner control of mutation and
  cache invalidation. Have recipe replay use the same operations as the
  walker. Check that adding a term after reduction makes the next reduction
  see it, both with and without an active scratch.
- **Tie memo lifetime to graph lifetime.** Give a temporary graph its own
  ID-keyed state. Test a temporary proof followed by reuse of the same
  numeric ID for an unrelated live term.
- **Then separate the engine and block prover.** Let the engine own live
  facts and the block prover own cube assumptions and scratch reuse. Make
  the existing [mirror operation](../../src/verify/context/prove.rs#L6)
  the explicit connection. A change to a proof tier should then leave
  the rules for mutating the live graph untouched.
