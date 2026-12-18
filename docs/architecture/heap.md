<sub>[← Map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · [③ Driver](driver.md) · **④ Heap** · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · [★ Index](invariants.md)</sub>

# ④ The symbolic heap

Tracks which locations a path holds permission to, how much, and with which
value. The heap is a persistent value **outside** the e-graph. Permission
amounts become e-graph terms only when the prover needs them.

[All modules](modules.md) · [Symbolic heap](#symbolic-heap) · [Contracts](#contract-invariants) · [Diagrams](#how-it-works) · [Internal rules](#internal-invariants)

## Symbolic heap

Represent ownership along a path and return a new heap after each successful update.

| Boundary | What to know |
|---|---|
| **Interface** | With a context and path guards, [`read` and `perm`](../../src/verify/heap/interface.rs#L247) query a location. `produce` and `write` return a heap. [`consume`](../../src/verify/heap/interface.rs#L410) returns a heap and value or an error. `merge` takes a condition, two heaps and the join region. |
| **Owned state** | Groups of ground and quantified chunks, presence conditions, permission trees, values, debit histories and the heap region. |
| **Decisions** | How to consolidate aliases, check agreement, choose a consume strategy and combine branches without double-counting shares. |
| **Contract** | The walker must establish [reachability](#region-relative) and [non-negative amounts](#amounts-non-negative). [Certificate walks](#no-join-in-cert-walk) are straight-line. |
| **Internal rules** | [Gate amounts by presence](#presence-gates-amount), [agree before taking](#agree-before-take) and [preserve debit prefixes](#taken-append-only). |
| **Dependencies** | [Prover](prover.md) for equality, arithmetic and obligations. Quantified permissions also call [back into evaluation](../../src/verify/heap/quantified_permissions.rs#L41). |
| **Helpers** | Views resolve addresses. Algebra manipulates amounts. Holders keep amounts with their guards. Amount builders materialize terms on demand. |

## How it works

[Data model](#data-model) · [Consume](#consume-cheapest-rung-first) · [Join](#join-at-a-control-flow-merge) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Open questions](#open-questions)

The intended API for heap operations is [`heap/interface.rs`](../../src/verify/heap/interface.rs).
[Additional exports](../../src/verify/heap/mod.rs#L13) support snapshots,
restrictions and read resolution. The [walker](../../src/verify/declaration.rs#L1512)
uses these helpers directly. See [boundary leaks](modules.md#where-the-boundaries-leak).

**What survives a branch?** Suppose only the true arm holds full permission
to `x.f`. At the join the chunk can still say “full”. Its *presence* says
“only when the condition holds”. Reading the amount alone would give the
false arm permission too. When both arms hold the location, the join instead
selects between their cells.

This split also explains the boundary with the [prover](prover.md).
The heap decides which chunks could supply a demand. It can try a cheap
proof, keep the original heap on failure, and try a more expensive way to
satisfy the same demand.

## Data model

```mermaid
classDiagram
    class Heap {
        groups: LocationKind → Group
        region: cube the heap was built in
    }
    class LocationKind {
        field or predicate
        value type
        permission bound
    }
    class Group {
        singles: one Chunk per address class
        sets: QuantChunk list
    }
    class Holder {
        presence: Cube
        body
    }
    class Chunk {
        address class
        Cell
    }
    class Cell {
        perm: ChunkPerm
        value
    }
    class QuantChunk {
        origin: SetId
        taken: append-only debits
        SetBody
    }
    class ChunkPerm {
        <<tree>>
        Zero
        Leaf: e-class + wildcard flag
        Gate: cube, then
        Select: cond, then, else
    }
    Heap --> LocationKind
    Heap --> Group
    Group --> Chunk
    Group --> QuantChunk
    Holder <|-- Chunk
    Holder <|-- QuantChunk
    Chunk --> Cell
    Cell --> ChunkPerm
```

A predicate is just a location kind with no permission bound, so it gets no
bound or non-aliasing axioms. `fold` and `unfold` are not heap operations: the
walker lowers them to a consume and a produce.

### When can a heap be used?

The heap’s *region* records where it was built. A holder’s *presence*
adds a condition inside that region. Together they say when a chunk exists.
[`Heap::at`](../../src/verify/heap/mod.rs#L731) checks that the use reaches
the region before rebasing the heap. Treating an unreachable heap as empty
would let a query prove `perm(x.f) == none` just because the label was never
reached.

Keeping [presence separate](../../src/verify/heap/holder.rs#L319) also
preserves the branch condition for a later consume. Folding it into the
amount too soon can hide the split that the proof needs.

## Consume, cheapest rung first

`heap_subtract_inner` in [`algebra/consume.rs`](../../src/verify/heap/algebra/consume.rs#L124).
The rung order is tuned for cost; reordering it once cost 36×.

```mermaid
flowchart TD
    start["consume(location, amount)"] --> sets{"kind holds<br/>quantified sets?"}
    sets -- "yes" --> agree["tie values: assume_agreement"] --> ground
    sets -- "no" --> ground{"ground chunk at<br/>this address class?"}
    ground -- "no" --> sat["saturate live graph,<br/>retry"] --> summ
    ground -- "yes" --> wild{"wildcard demand?"}
    wild -- "yes" --> dw["debit_wildcard:<br/>prove held > 0, take fresh r < held"]
    wild -- "no" --> p1{{"exact take · Probe"}}
    p1 -- "fail" --> p2{{"exact take · QuantifierFree"}}
    p2 -- "fail" --> summ["summarized fallbacks:<br/>pc-aliases, Σ-ite share"]
    summ -- "fail" --> ob["exact take · Obligation"]
    ob -- "fail" --> qp["set path:<br/>set_shares, then all_shares"]
    qp -- "fail" --> err[/"InsufficientPermission"/]
    p1 & p2 & summ & ob & qp & dw -- "ok" --> done[/"new heap + value taken"/]
    classDef fast fill:#fef3c7,stroke:#b45309,color:#451a03
    class p1,p2 fast
    classDef stop fill:#ffe4e6,stroke:#be123c,color:#4c0519
    class err stop
    classDef out fill:#ccfbf1,stroke:#0f766e,color:#042f2e
    class done out
```

Heaps are immutable values, so a failed rung leaves the input heap untouched.
The only things a failed attempt adds to the graph are terms, or facts that
hold anyway.

## Join at a control-flow merge

```mermaid
flowchart LR
    a["arm A heap"] --> drop{"arm dead?"}
    b["arm B heap"] --> drop
    drop -- "drop dead arm" --> m["merge_heaps<br/>per address class"]
    m --> both["held on both arms:<br/>Chunk::zip + Cell::join → Select"]
    m --> one["held on one arm:<br/>Holder::under the arm literal"]
    m --> qs["sets: keep shared taken prefix,<br/>gate the suffixes per arm"]
    both & one & qs --> ax["assume_location_axioms"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class a,b state
```

## Parts

| Part | File | Role |
|---|---|---|
| Interface | [`interface.rs`](../../src/verify/heap/interface.rs) | read, framing, perm, produce, consume, write, merge, union |
| Core types | [`mod.rs`](../../src/verify/heap/mod.rs) | `ChunkPerm`, `Heap`, `Group`, region, `effective_pc` |
| Holders | [`holder.rs`](../../src/verify/heap/holder.rs) | `Holder<F>` (presence + body), `Cell`, `Chunk`, `SetBody`, `Debit`. Keeps the amount private. |
| Views | [`view.rs`](../../src/verify/heap/view.rs) | Who holds an address, the total amount, resolving the value, taking a share |
| Cubes | [`cond.rs`](../../src/verify/heap/cond.rs) | Literal cubes: `meet`, `holds_under`, negation |
| Agreement | [`agree.rs`](../../src/verify/heap/agree.rs) | One value per location: `assume_agree`, `joint_value` |
| Values | [`value.rs`](../../src/verify/heap/value.rs) | Building values for scalars and maps: join, sum, write |
| Permission algebra | [`algebra/perm.rs`](../../src/verify/heap/algebra/perm.rs) | Sums, per-leaf proofs, add/subtract, wildcard sums |
| Produce | [`algebra/produce.rs`](../../src/verify/heap/algebra/produce.rs) | Adding a chunk, consolidating, location axioms |
| Consume | [`algebra/consume.rs`](../../src/verify/heap/algebra/consume.rs) | The ladder above, and wildcard debits |
| Lookup | [`algebra/lookup.rs`](../../src/verify/heap/algebra/lookup.rs) | Ground match, pc-alias probes |
| Combine | [`algebra/combine.rs`](../../src/verify/heap/algebra/combine.rs) | Join (`merge_heaps`), sum (`union_heaps`), give-back |
| Quantified permissions | [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs) | Well-formedness, inverse functions, `qp_perm_at`, covering, takes |
| Amounts | [`amount.rs`](../../src/verify/heap/amount.rs) | Exact quantified-amount terms; set agreement |
| Spread / restrict | [`spread.rs`](../../src/verify/heap/spread.rs), [`restrict.rs`](../../src/verify/heap/restrict.rs) | Spread value maps; footprint-restricted snapshots |

## Invariants

[View all invariants by category and status](invariants.md)

### Contract invariants

#### `REGION-RELATIVE`

Presences are relative to the heap's `region`. Every interface method works
under `effective_pc = region ∧ pc`, and using a heap requires proving its region
under the use's pc (a label may not have been reached).

- **Established** — [`mod.rs`](../../src/verify/heap/mod.rs#L744), [`interface.rs`](../../src/verify/heap/interface.rs#L14).
- **Relied on** — `get_heap` in [`eval.rs`](../../src/verify/eval.rs#L367).

#### `AMOUNTS-NON-NEGATIVE`

Every amount that reaches a chunk is ≥ 0. This is checked *outside* the heap, by
the walker's obligations. Wildcards are positive by construction.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L3130); the QP check in [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs#L118).
- **Relied on** — the early exit for monotone sums in [`perm.rs`](../../src/verify/heap/algebra/perm.rs#L223).

#### `NO-JOIN-IN-CERT-WALK`

Join, sum and write never run in a certificate walk, and chunks there are
unconditional.

- **Established** — [`value.rs`](../../src/verify/heap/value.rs#L144).
- **Relied on** — [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L47), [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L62).

### Internal invariants

#### `PRESENCE-GATES-AMOUNT`

A chunk's amount means nothing without its presence cube. Every reader goes
through `gated_perm` / `perm_under`; reading the bare amount would report a
conditionally held chunk as fully held.

- **Established** — module doc of [`holder.rs`](../../src/verify/heap/holder.rs#L4).
- **Relied on** — [`view.rs`](../../src/verify/heap/view.rs#L172), [`lookup.rs`](../../src/verify/heap/algebra/lookup.rs#L23), [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L186).

#### `CONSOLIDATE-BEFORE-PAIRING`

Groups are not kept consolidated. Anything that pairs chunks by address class
must consolidate first.

- **Established** — `consolidate_kind` in [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L346).
- **Relied on** — the `chunk_canon` assert in [`mod.rs`](../../src/verify/heap/mod.rs#L903); [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L52).

#### `STALE-VALUE-ONLY-UNDER-POSITIVE-SHARE`

A drained chunk is dropped only when every leaf const-folds to 0. A chunk with a
residue such as `1 - ite(b,1,0)` stays with its old value, and that value is used
only through `Shares`, guarded by `0 < perm`.

- **Established** — [`view.rs`](../../src/verify/heap/view.rs#L17), `is_emptied` in [`holder.rs`](../../src/verify/heap/holder.rs#L397).
- **Relied on** — `value_at` in [`view.rs`](../../src/verify/heap/view.rs#L828); `joint_value` in [`agree.rs`](../../src/verify/heap/agree.rs#L61).

#### `LOCATION-AXIOMS-GATED`

After every produce and join, the bound axiom (`cube ∧ arm ⇒ leaf ≤ bound`) and
non-aliasing (bare `Leaf` amounts only) are assumed, each gated by region,
presence and arm.

- **Established** — `assume_location_axioms` in [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L174).

#### `SELECT-ARMS-EXCLUSIVE`

The arms of `Select` / `Gate` are mutually exclusive, so each leaf is a whole
amount on its own path. Adding to a tree distributes into the leaves.

- **Established** — [`mod.rs`](../../src/verify/heap/mod.rs#L119).
- **Relied on** — the per-leaf bound axiom; `prove_perm_leaves` in [`perm.rs`](../../src/verify/heap/algebra/perm.rs#L218).

#### `INJECTIVITY-BEFORE-INVERSE`

The inverse-function axiom of a quantified permission is assumed only after
injectivity was proven under the same pc. An inverse for a non-injective
receiver would make later assertions vacuous.

- **Established** — [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs#L250).

#### `QP-ADDRESS-GATE`

`qp_perm_at` gates its answer by `e(inv(addr)) == addr`, so it is sound for *any*
inverse, even an unconstrained one.

- **Established** — [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs#L861).

#### `AMOUNT-MIRRORS-QP-PERM-AT`

`amount::Builder::set_amount` must produce exactly the same amount as
`qp_perm_at`, because agreement and spread facts are conditioned on it.
`HELIUM_CHECK_AMOUNTS` checks this at runtime.

- **Established** — [`amount.rs`](../../src/verify/heap/amount.rs#L23).

#### `TAKEN-APPEND-ONLY`

Copies of one quantified set share their `origin` and a common prefix of debits.
A join keeps the shared prefix and gates each arm's suffix.

- **Established** — [`holder.rs`](../../src/verify/heap/holder.rs#L469).
- **Relied on** — [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L165).

#### `AGREE-BEFORE-TAKE`

Before a holder gives up its share, its value is tied to every other holder's,
so the location's value survives the take.

- **Established** — [`interface.rs`](../../src/verify/heap/interface.rs#L410), `hand_over` at [`#L688`](../../src/verify/heap/interface.rs#L688).

#### `WILDCARD-BY-PROVENANCE`

Whether an amount is a wildcard is decided by the `Leaf.wild` flag, never by what
its e-class contains.

- **Established** — [`mod.rs`](../../src/verify/heap/mod.rs#L157).

## Shortcuts

A read can be expensive even when there is enough permission. Helium may
need to find aliases, reconcile their values and prove the total share
positive. The first shortcuts below remove those costs when one chunk or an
earlier proof already suffices.

None of these has a config switch.

| Shortcut | Where | What it skips | Can change a verdict? |
|---|---|---|---|
| Sole-chunk fast path | [`view.rs`](../../src/verify/heap/view.rs#L163) | Agreement and ite building when one chunk covers the location | Precision; relies on non-aliasing |
| `Positivity::Proven` | [`view.rs`](../../src/verify/heap/view.rs#L98) | Re-proving `0 < perm` | No |
| Literal checks (`known_real`) | [`perm.rs`](../../src/verify/heap/algebra/perm.rs#L325) | A prover call | No |
| Structural positivity (`perm_sign`, …) | [`perm.rs`](../../src/verify/heap/algebra/perm.rs#L107) | Z3 on wildcard-scaled leaves | Completeness only |
| `has_wildcard` | [`holder.rs`](../../src/verify/heap/holder.rs#L192) | The wildcard sum path | No |
| Amount memo (`Builder.memo`) | [`amount.rs`](../../src/verify/heap/amount.rs#L104) | Rebuilding amount terms | No |
| Shared inverse axioms by shape | [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs#L321) | Duplicate inverse quantifiers | No (argued sound) |
| `scratch_alias_partners` | [`lookup.rs`](../../src/verify/heap/algebra/lookup.rs#L140) | Clone + saturate when the pc equals the block cube | No |
| `zero_demand_settled` | [`consume.rs`](../../src/verify/heap/algebra/consume.rs#L63) | Re-asking an unchanged probe | No |
| `path_effort` | [`perm.rs`](../../src/verify/heap/algebra/perm.rs#L310) | Z3 with quantifiers for partial sums | Completeness only |
| Non-aliasing only on bare leaves | [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L242) | Some disequalities | Completeness only |

Prover calls from the heap by effort level, which decides whether Z3 may run (see [⑤](prover.md)):
**Obligation** about 20 sites (final takes, framing, totals, QP checks);
**Probe** about 13 (first-try takes, fast paths, covering);
**QuantifierFree** 3 (second-try take, `value_at`, partial sums).

## Open questions

- **Comment contradicts code:** [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L165)
  says "Sets are never dropped from a heap", but `take_from_qp` drops emptied
  sets ([`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs#L1148)).

- **`union_heaps` does not re-assume the location axioms**, unlike produce and
  merge. Is that intended?
