<sub>[← Map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · [③ Driver](driver.md) · [④ Heap](heap.md) · **⑤ Prover** · [⑥ Rewriting + Z3](rewrite-z3.md) · [★ Index](invariants.md)</sub>

# ⑤ The prover: `prove_under_pc`

Answers `pc ⇒ goal` by trying a ladder of tiers, cheapest first. Helium
memoizes proven answers. “Not proven” is always safe.

[All modules](modules.md) · [Prover and scratch](#prover-and-scratch) · [Contracts](#contract-invariants) · [Diagrams](#how-it-works) · [Internal rules](#internal-invariants)

## Prover and scratch

Answer guarded queries within a budget. Only the context can access [`BlockScratch`](../../src/verify/context/scratch.rs#L75). The context mirrors live graph writes into that working copy.

| Boundary | What to know |
|---|---|
| **Interface** | [`prove_under_pc(goal, pc, effort, obligation)`](../../src/verify/context/prove.rs#L117) returns a Boolean. The walker brackets method block bodies with [`begin_block(cube)` and `end_block()`](../../src/verify/context/prove.rs#L315). Use [`assume_guarded`](../../src/verify/context/mod.rs#L714) for path facts. |
| **Owned state** | Live graph, fixpoint cache, current cube, scratch mirror, dead-block flag and proof memos. The context also holds the unit environment and Z3 translator. |
| **Decisions** | When to saturate, when to clone or refine a scratch and how to escalate a failed query. |
| **Contract** | [False means unproven](#prover-false-conservative). Writers must [guard assumptions](#guarded-assumptions-only), [invalidate cached work](#clean-invalidated-on-change) and [respect ID lifetimes](#throwaway-ids-dont-leak). |
| **Internal rules** | Read a scratch [under its own cube](#scratch-read-under-own-cube), [import raw IDs](#import-raw-ids) and [restore all guards](#cube-guarded-export) on export. |
| **Dependencies** | E-graph analysis, [rewrite rules](rewrite-z3.md#rewrite-rules), [Z3](rewrite-z3.md#z3-solver) and the [registry](driver.md#registry-and-certificates). |
| **Helpers** | `graph_utils.rs` runs bounded rule sets. Stats count prover work. Scratch translates IDs and mirrors updates. |

## How it works

[Ladder](#the-prover-ladder) · [Effort](#z3-and-the-effort-limit) · [State](#what-the-prover-keeps-between-queries) · [Scratch](#scratch-graph-lifecycle-methods-only) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Open questions](#open-questions)

**What can a proof be reused for?** Suppose a block runs under `b` and an
instruction adds the guard `c`. The block’s private working graph (the
*scratch*) can assume `b` once for many queries. The shared graph for this
unit (the *live graph*) can only record the result as `b ∧ c ⇒ goal`.
Dropping `b` would let a proof from one branch escape into the other.

**How far should a query go?** Each step below is a *tier*. The caller
sets an [effort limit](#z3-and-the-effort-limit). A failed heap probe can
lead to another way to [consume permission](heap.md#consume-cheapest-rung-first).
A failed final obligation is a verification error. This is why the cheap
tiers can give up without deciding whether the goal is false.

## The prover ladder

[`context/prove.rs`](../../src/verify/context/prove.rs#L117)

```mermaid
flowchart TD
    q["prove_under_pc(goal, pc, effort)"] --> t1{{"1 · inconsistent?<br/>true ≡ false"}}
    t1 -- "yes" --> yes[/"proven"/]
    t1 --> t2{{"2 · dead_block?<br/>block cube unsatisfiable"}}
    t2 -- "yes" --> yes
    t2 --> t3{{"3 · goal_true?<br/>goal already true"}}
    t3 -- "yes" --> yes
    t3 --> t4{{"4 · refuted?<br/>not for Obligation"}}
    t4 -- "yes" --> no[/"not proven"/]
    t4 --> t5{{"5 · memo<br/>pc ⇒ goal already true"}}
    t5 -- "yes" --> yes
    t5 --> t6["6 · saturate live graph"]
    t6 -- "true" --> yes
    t6 --> inb{"in a method block?"}
    inb -- "yes" --> s["7a · block scratch:<br/>reduce, then saturate,<br/>then ite_decompose"]
    inb -- "no" --> c["7b · clone + assume pc,<br/>probe, ite_decompose"]
    s & c --> solved{"Goal proved?"}
    solved -- "yes" --> rec["record_proven"] --> hit[/"proven"/]
    solved -- "no" --> next["Check effort ↓"]
    classDef fast fill:#fef3c7,stroke:#b45309,color:#451a03
    class t1,t2,t3,t4,t5 fast
    classDef stop fill:#ffe4e6,stroke:#be123c,color:#4c0519
    class no stop
    classDef out fill:#ccfbf1,stroke:#0f766e,color:#042f2e
    class yes,hit out
```

### Z3 and the effort limit

If tier 7 fails, `effort` determines whether the prover can call Z3 and
whether it can retry with program quantifiers.

```mermaid
flowchart TD
    eff{"effort"}
    eff -- "Probe" --> no[/"not proven"/]
    eff -- "QuantifierFree / Obligation" --> z1["8 · Z3 without<br/>program quantifiers"]
    z1 -- "unsat" --> rec["record_proven"] --> yes[/"proven"/]
    z1 -- "fail, Obligation only" --> z2["9 · Z3 with<br/>program quantifiers"]
    z1 -- "fail, QuantifierFree" --> no
    z2 -- "unsat" --> rec
    z2 -- "fail" --> fm[("failed-query memo")] --> no
    classDef fast fill:#fef3c7,stroke:#b45309,color:#451a03
    class fm fast
    classDef stop fill:#ffe4e6,stroke:#be123c,color:#4c0519
    class no stop
    classDef out fill:#ccfbf1,stroke:#0f766e,color:#042f2e
    class yes out
```

| Effort | Tiers allowed | Used for | Call sites |
|---|---|---|---|
| `Obligation` | All, Z3 last (twice when there are quantifiers) | A goal whose failure is a verification error | 36 |
| `Probe` | E-graph tiers only | A question whose "no" leads to a sound fallback | 21 |
| `QuantifierFree` | E-graph tiers + Z3 without program quantifiers | A fallback that is sound but less precise | 3 |

`ite_decompose` (tier 7) never case-splits. It finds `ite(c, e, true)` in the
goal's class, assumes `c` and continues on `e`. A goal that needs reasoning by
cases over an opaque condition is reported unproven **by design**.

## What the prover keeps between queries

`VerifyContext` ([`context/mod.rs`](../../src/verify/context/mod.rs#L40)) has
25 fields, counting `static_rules` and `static_reduce` separately. The
earlier map counted 24. See [which state crosses the boundary](modules.md#the-context-exposes-shared-state).

```mermaid
flowchart LR
    subgraph ENG["Engine"]
        eg[("egraph")]
        rules["static_rules · static_reduce<br/>axiom_rules"]
        clean{{"clean<br/>fixpoint cache"}}
    end
    subgraph BLK["Block prover"]
        cube["current_cube · in_block"]
        scr[("scratch")]
        dead["block_dead"]
        pi{{"proven_imps"}}
    end
    subgraph ENV["Read-only unit environment"]
        env["decls · interner · groups<br/>config · certs · fn_certs<br/>has_wildcard"]
    end
    subgraph IDS["Id counters"]
        ids["fresh_counter · heap_id_counter<br/>fresh_types"]
    end
    subgraph SIDE["Heap and certificate side state"]
        side["spread_fns · call_snaps · recipe"]
    end
    reg[("alloc: FuncRegistry<br/>shared across units")]
    z3["z3translator"]
    ENG <-- "add / union mirror<br/>every op into scratch" --> BLK
    ENV --> ENG
    reg --> rules
    ENG --> z3
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class eg,scr,reg state
    classDef fast fill:#fef3c7,stroke:#b45309,color:#451a03
    class clean,pi fast
```

The main seam is that `add` and `union` update both the engine (graph plus
`clean`) and the block prover (the scratch mirror).
[`prove.rs`](../../src/verify/context/prove.rs#L6) says this is why the two
stay in one type. Splitting them into an `Engine` and a `BlockProver`, with the
mirror hook as the only interface between them, would let each enforce its own
invariants.

## Scratch graph lifecycle (methods only)

[`context/scratch.rs`](../../src/verify/context/scratch.rs)

```mermaid
stateDiagram-v2
    [*] --> NoScratch
    NoScratch --> Built: build
    Built --> Dead
    Built --> Kept
    Kept --> Built: refine
    Kept --> NoScratch: discard
    Built --> NoScratch: end_block
    Dead --> NoScratch: end_block
    Built --> Detached
    Detached --> Built
```

| Transition | What happens |
|---|---|
| Build | `ensure_scratch` clones the ground graph and unions the cube literals. An inconsistent build sets `block_dead`. |
| While built | Mirror ground `add` and `union`, import goal and pc terms, then reduce or saturate. |
| Keep | `end_block_keeping_scratch` retains the graph for a single in-line successor. |
| Reuse or discard | At `begin_block`, refine a kept scratch with the extra literals if it serves the new cube. Otherwise drop it. |
| Detach | `with_scratch_graph` detaches the graph for the duration of a closure and restores it on return. |

A block scratch and a throwaway clone have different lifetimes. Functions
and resources [clone per probe](../../src/verify/context/prove.rs#L97).
For a check such as [quantifier well-definedness](driver.md#forall-wd-isolated),
[`with_scratch_graph`](../../src/verify/context/prove.rs#L980) temporarily
replaces the live graph, pauses recipe recording and uses a
[temporary Z3 solver](../../src/verify/z3/mod.rs#L206). Any cache keyed by
graph IDs must respect that boundary. See [the memo issue](#open-questions).

## Parts

| Part | File | Role |
|---|---|---|
| Context | [`context/mod.rs`](../../src/verify/context/mod.rs) | `VerifyContext`, `add`/`union`, `saturate`/`reduce`, guarded assumptions |
| Ladder | [`context/prove.rs`](../../src/verify/context/prove.rs) | `prove_under_pc`, `ite_decompose`, `prove_by_z3`, `with_scratch_graph` |
| Scratch | [`context/scratch.rs`](../../src/verify/context/scratch.rs) | Per-block scratch graph: build, mirror, import, refine |
| Rule runner | [`context/graph_utils.rs`](../../src/verify/context/graph_utils.rs) | `run_rules_until`: node and iteration limits, early stops |
| Stats | [`verify/stats.rs`](../../src/verify/stats.rs) | Per-tier counters, gated by the `perf_regression` test |

## Invariants

[View all invariants by category and status](invariants.md)

### Contract invariants

#### `PROVER-FALSE-CONSERVATIVE`

A shortcut that gives up answers "not proven"; it never answers "proven"
without a proof. Effort levels only remove tiers. Weakening a call can cost
precision, never soundness.

- **Established** — the `Effort` doc in [`prove.rs`](../../src/verify/context/prove.rs#L46).

#### `GUARDED-ASSUMPTIONS-ONLY`

A fact that holds on one path enters the live graph only as `guards ⇒ fact`
merged with `true`, never as `fact` itself. Only unconditional facts live
unguarded in the live graph.

- **Established** — `assume_guarded` in [`context/mod.rs`](../../src/verify/context/mod.rs#L706).
- **Relied on** — the saturate tier, and Z3, which sees the whole live graph.

#### `INCONSISTENT-IS-IN-GRAPH`

An inconsistent class immediately merges `true` with `false`, so tier 1 needs
only two `find`s.

- **Established** — `modify` in [`analysis.rs`](../../src/verify/analysis.rs#L675).

#### `KNOWN-MERGES-LITERAL`

A class that const-folds to a literal is merged with that literal's node. This
makes `find(x) == find(true)` checks complete, and also makes the `true` class
very large.

- **Established** — [`analysis.rs`](../../src/verify/analysis.rs#L661).

#### `THROWAWAY-IDS-DONT-LEAK`

State keyed by e-graph id must not outlive a throwaway clone, because ids minted
in the clone are reused later by the live graph.
- **Handled** — memo overlays ([`memo.rs`](../../src/verify/rewrite/memo.rs#L84)), Z3 `enter_scratch`, `call_snaps`, `OBS_CACHE`.
- **Not handled for `proven_imps`.** See [open questions](#open-questions).

#### `CLEAN-INVALIDATED-ON-CHANGE`

The `clean` fixpoint cache must be cleared whenever a node or union lands.
`add`/`union` do this, but direct `&mut ctx.egraph` writes bypass it. See [open questions](#open-questions).

- **Established** — [`context/mod.rs`](../../src/verify/context/mod.rs#L290).

### Internal invariants

#### `CUBE-GUARDED-EXPORT`

A verdict proven in a block is recorded under `cube ++ delta`, never the bare
delta. Otherwise a dead arm's `assert false` would merge `false` with `true` in
the live graph.

- **Established** — [`prove.rs`](../../src/verify/context/prove.rs#L193).

#### `SCRATCH-NO-PRIVATE-FACTS`

The scratch holds only its clone, the cube, mirrored live operations, imported
terms and rule output. There is deliberately no way to assume a fact in the
scratch alone.

- **Established** — module doc of [`scratch.rs`](../../src/verify/context/scratch.rs#L6).

#### `SCRATCH-READ-UNDER-OWN-CUBE`

The scratch is read only when the cube it assumed equals the current cube.

- **Established** — the `assert_eq!` in `block_scratch` ([`prove.rs`](../../src/verify/context/prove.rs#L929)); `serves`/`refine` in [`scratch.rs`](../../src/verify/context/scratch.rs#L113).

#### `IMPORT-RAW-IDS`

Live ids are translated into the scratch without canonicalizing them first;
canonicalizing would map every proven term to the scratch's `true`. Ids below
the watermark are identical in both graphs.

- **Established** — [`scratch.rs`](../../src/verify/context/scratch.rs#L212), watermark at [`#L82`](../../src/verify/context/scratch.rs#L82).

#### `GOAL-STOP-THROWAWAY-ONLY`

A rule run that stops as soon as the goal is proven is used only on throwaway
probes. `saturate` and `saturate_scratch` always run to the fixpoint or a limit.

- **Established** — [`graph_utils.rs`](../../src/verify/context/graph_utils.rs#L35).

## Shortcuts

A cache hit is useful only while its evidence still applies. The `clean`
flag depends on the graph staying unchanged. A scratch depends on its cube.
An ID in a memo depends on the graph that allocated it. These give three
different reasons to invalidate cached work.

| Shortcut | Where | What it skips | Can change a verdict? | Switch |
|---|---|---|---|---|
| inconsistent / dead_block / goal_true | [`prove.rs`](../../src/verify/context/prove.rs#L128) | Everything after | No (vacuous or already true) | — |
| `refuted` | [`prove.rs`](../../src/verify/context/prove.rs#L148) | The rest of the ladder | No (answers "not proven") | `Effort` |
| memo / `proven_imps` | [`prove.rs`](../../src/verify/context/prove.rs#L152) | Re-proving | **Yes if broken**: see [open questions](#open-questions) | `prover.oob_memo` |
| `clean` fixpoint cache | [`context/mod.rs`](../../src/verify/context/mod.rs#L526) | Re-running saturation on an unchanged graph | Completeness only | — |
| Scratch reuse across blocks | [`prove.rs`](../../src/verify/context/prove.rs#L315) | Per-obligation clones | Completeness only (history-dependent) | — |
| Reduce before saturate | [`prove.rs`](../../src/verify/context/prove.rs#L458) | Full saturation | No | — |
| Node / iteration limits (100k / 100) | [`graph_utils.rs`](../../src/verify/context/graph_utils.rs#L87) | The rest of a run | Completeness only (`sat_bound_stops`) | — |
| `ite_decompose` rung escalation | [`prove.rs`](../../src/verify/context/prove.rs#L685) | Saturations | No | `prover.ite_decompose` |
| Z3 without quantifiers first | [`prove.rs`](../../src/verify/context/prove.rs#L774) | The quantified query | No | `Effort` |
| Failed Z3 query memo | [`prove.rs`](../../src/verify/context/prove.rs#L757) | Repeating a failed query until the facts change | Completeness only | — |

## Open questions

- **`proven_imps` can outlive a throwaway graph (latent soundness bug).**
  `with_scratch_graph` ([`prove.rs`](../../src/verify/context/prove.rs#L990))
  saves and restores `egraph`, `clean`, `scratch` and `in_block`, but not
  `proven_imps`. Inside the closure, a non-block `record_proven` stores
  `find(imp)` for an id that exists only in the clone. That id is later reused
  by the live graph for a different term, which can then hit the memo. Callers
  inside such closures include the QP checks and the amount checker. This needs
  `prover.oob_memo = true`, which is off by default. Fix: save and restore
  `proven_imps` like `clean`.

- **Direct writes to `ctx.egraph` bypass `clean` and the scratch mirror.**
  Recipe builds write the graph directly
  ([`declaration.rs`](../../src/verify/declaration.rs#L763),
  [`recipe.rs`](../../src/verify/rewrite/recipe.rs#L338)), so a following
  `reduce()` may wrongly skip. This costs completeness only. Making `egraph`
  private to an `Engine` type would rule it out.

- **A truncated run is recorded as clean** ([`context/mod.rs`](../../src/verify/context/mod.rs#L549)):
  hitting the node or iteration limit still marks the graph saturated. This
  costs completeness only.

- **Memo docs disagree with the code** ([`memo.rs`](../../src/verify/rewrite/memo.rs#L137)):
  scratch scopes are documented to read the base memo, but don't, and the
  `detached` flag is never read. This costs speed only.
