[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# The symbolic heap

A branch can change **how much** of a location the verifier owns, **when**
it owns it, or **which value** it holds. A heap records these separately.
The branch in the [worked example](walkthrough.md#two-snapshots) changes only the value.
If just one arm held the field, preserving the condition would be essential
to prevent a read on the other arm.

## Symbolic heap

Updates return a new heap. The caller can retain earlier heaps for joins
and old-state reads.

| Boundary | What to know |
|---|---|
| **Interface** | [`read`](../../src/verify/heap/interface.rs#L268) and [`perm`](../../src/verify/heap/interface.rs#L352) query a location. [`produce`](../../src/verify/heap/interface.rs#L365), [`consume`](../../src/verify/heap/interface.rs#L400) and [`write`](../../src/verify/heap/interface.rs#L599) update ownership or values. [`merge`](../../src/verify/heap/interface.rs#L654) combines alternatives. [`union`](../../src/verify/heap/interface.rs#L668) combines simultaneous holdings. |
| **Owned state** | Groups of ground and quantified chunks, presence conditions, permission trees, values, debit histories and the heap region. |
| **Decisions** | How to consolidate aliases, check agreement, choose a consume strategy and combine branches without double-counting shares. |
| **Contract** | The walker must establish [reachability](#region-relative) and [non-negative amounts](#amounts-non-negative). [Certificate walks](#no-join-in-cert-walk) are straight-line. |
| **Internal rules** | [Gate amounts by presence](#presence-gates-amount), [agree before taking](#agree-before-take) and [preserve debit prefixes](#taken-append-only). |
| **Dependencies** | [Prover](prover.md) for equality, arithmetic and obligations. Quantified permissions also call [back into evaluation](../../src/verify/heap/quantified_permissions.rs#L41). |
| **Helpers** | Views resolve addresses. Algebra manipulates amounts. Holders keep amounts with their guards. Amount builders materialize terms on demand. |

[Data model](#data-model) · [Consume](#consume-cheapest-rung-first) · [Join](#join-at-a-control-flow-merge) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Open questions](#open-questions)

The intended API for heap operations is [`heap/interface.rs`](../../src/verify/heap/interface.rs).
[Additional exports](../../src/verify/heap/mod.rs#L14) support snapshots,
restrictions and read resolution. The [walker](../../src/verify/declaration.rs#L1483)
uses these helpers directly. See [boundary leaks](modules.md#where-the-boundaries-leak).

The heap and [prover](prover.md) divide the work of consumption.
The heap decides which chunks could supply a demand. It can try a cheap
proof, keep the original heap on failure, and try a more expensive way to
satisfy the same demand.

## Data model

```mermaid
flowchart TD
    h["Heap • region"] --> g["Group per location kind"]
    g --> one["Point • presence and address"]
    g --> many["Quantified set • presence and origin"]
    one --> cell["Cell • permission tree and value"]
    many --> body["Set body and debit history"]
    cell --> perm["Zero • Leaf • Gate • Select"]
```

The [group](../../src/verify/heap/mod.rs#L657) stores `points` and `sets`.
A [ground chunk](../../src/verify/heap/holder.rs#L249) is a `Holder<Point>`,
a [quantified chunk](../../src/verify/heap/holder.rs#L448) a `Holder<SetBody>`.
[Holders](../../src/verify/heap/holder.rs#L45) pair a body with its presence. The [permission tree](../../src/verify/heap/mod.rs#L156)
keeps a literal or symbolic amount at a leaf, together with its wildcard
provenance. `Gate` restricts a subtree to a condition. `Select` chooses one
of two alternatives. Neither operation sums permissions.

A predicate is just a location kind with no permission bound, so it gets no
bound or non-aliasing axioms. The walker implements `fold` and `unfold`
through consumption and production.

### When can a heap be used?

The heap’s *region* records where it was built. A holder’s *presence*
adds a condition inside that region. Together they say when a chunk exists.
[`Heap::at`](../../src/verify/heap/mod.rs#L735) checks that the use reaches
the region before rebasing the heap. Treating an unreachable heap as empty
would let a query prove `perm(x.f) == none` just because the label was never
reached.

[Labels](../../src/verify/declaration.rs#L178) retain the heap in the
label’s region. A method contract instead reconstructs the old heap by
[projecting a snapshot](../../src/verify/declaration.rs#L1381). Compare
[the two snapshots](walkthrough.md#two-snapshots) in the example.

Keeping [presence separate](../../src/verify/heap/holder.rs#L304) also
preserves the branch condition for a later consume. Folding it into the
amount too soon can hide the split that the proof needs.

## Consume, cheapest rung first

[`heap_subtract_inner`](../../src/verify/heap/algebra/consume.rs#L125)
tries progressively more expensive ways to cover one demand. A failed
attempt leaves the input heap available for the next one. It may already
have added terms to the graph.

| Decision | What happens |
|---|---|
| Are there quantified holders? | [Relate overlapping values](../../src/verify/heap/interface.rs#L410) before transferring any share. |
| Can a ground chunk supply the demand? | For a wildcard, prove positivity and take a fresh positive fraction below the amount held. For an exact demand, try [`Probe` then `QuantifierFree`](../../src/verify/heap/algebra/consume.rs#L262). |
| Is the address missing? | Saturate and retry. On [retry](../../src/verify/heap/algebra/consume.rs#L160), known-positive demands go to summaries before the zero-demand probe. An unchanged saturation lets the heap skip that probe. |
| Is ownership split across aliases? | Try path-specific aliases and a sum of conditional shares. A final exact take can use [`Obligation`](prover.md#effort). |
| Can sets contribute? | [`subtract_location`](../../src/verify/heap/algebra/consume.rs#L553) handles quantified sets and combinations of holders. Failure to cover the demand is an insufficient-permission error. |

[`Taken`](../../src/verify/heap/mod.rs#L629) distinguishes a set, a single
location and a `Share` debit for a demand split across holders.

## Join at a control-flow merge

The [walker](../../src/verify/declaration.rs#L185) discards a dead arm if it can.
When [merging two live arms](../../src/verify/heap/algebra/combine.rs#L41)
selected by `b` and `¬b`, consider one location or set at a time.

| Incoming ownership | Result at the join | Why |
|---|---|---|
| Full share only on the first arm | Keep the share under `b` | The other arm cannot use it. |
| Full share on both arms with values `x` and `y` | Full share with value `ite(b, x, y)` | The two arms are alternatives. |
| Copies of the same quantified set | Keep common debits once and guard the two suffixes | A debit made before the branch must affect both arms exactly once. |

[Consolidating](#consolidate-before-pairing) addresses before pairing matters.
A proof can establish that two addresses are equal after the heap was
built. Pairing the original entries could then count the same address
more than once. See [merge and union](../../src/verify/heap/algebra/combine.rs)
and [debit history](#taken-append-only).

## Parts

| Part | File | Role |
|---|---|---|
| Interface | [`interface.rs`](../../src/verify/heap/interface.rs) | read, framing, perm, produce, consume, write, merge, union |
| Core types | [`mod.rs`](../../src/verify/heap/mod.rs) | `ChunkPerm`, `Heap`, `Group`, region, `effective_pc` |
| Holders | [`holder.rs`](../../src/verify/heap/holder.rs) | `Holder<F>` (presence + body), `Cell`, `Chunk`, `SetBody`, `Debit`. Keeps the amount private. |
| Views | [`view.rs`](../../src/verify/heap/view.rs) | Who holds an address, the total amount, resolving the value, taking a share |
| Cubes | [`cond.rs`](../../src/verify/heap/cond.rs) | Literal cubes with `meet`, `holds_under`, negation |
| Agreement | [`agree.rs`](../../src/verify/heap/agree.rs) | Value agreement via `assume_agree`, `joint_value` |
| Values | [`value.rs`](../../src/verify/heap/value.rs) | Join, sum and write for scalars and maps |
| Permission algebra | [`algebra/perm.rs`](../../src/verify/heap/algebra/perm.rs) | Sums, per-leaf proofs, add/subtract, wildcard sums |
| Produce | [`algebra/produce.rs`](../../src/verify/heap/algebra/produce.rs) | Adding a chunk, consolidating, location axioms |
| Consume | [`algebra/consume.rs`](../../src/verify/heap/algebra/consume.rs) | The ladder above, and wildcard debits |
| Lookup | [`algebra/lookup.rs`](../../src/verify/heap/algebra/lookup.rs) | Ground match, pc-alias probes |
| Combine | [`algebra/combine.rs`](../../src/verify/heap/algebra/combine.rs) | Join (`merge_heaps`), sum (`union_heaps`), give-back |
| Quantified permissions | [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs) | Well-formedness, inverse functions, `qp_perm_at`, covering, takes |
| Amounts | [`amount.rs`](../../src/verify/heap/amount.rs) | Exact quantified-amount terms and set agreement |
| Spread / restrict | [`spread.rs`](../../src/verify/heap/spread.rs), [`restrict.rs`](../../src/verify/heap/restrict.rs) | Spread value maps and footprint-restricted snapshots |

## Invariants

[View all invariants by boundary](invariants.md)

### Contract invariants

#### `REGION-RELATIVE`

Presences are relative to the heap's `region`. Every interface method works
under `effective_pc = region ∧ pc`, and using a labeled heap requires proving its region
under the use's pc (a label may not have been reached).

- **Established** — [`mod.rs`](../../src/verify/heap/mod.rs#L754), [`Heap::at`](../../src/verify/heap/mod.rs#L735).
- **Relied on** — `get_heap` in [`eval.rs`](../../src/verify/eval.rs#L361).

#### `AMOUNTS-NON-NEGATIVE`

The walker checks [non-negative amounts](../../src/verify/declaration.rs#L3096)
for addition and subtraction. Resource operations require a
[positive scale](../../src/verify/declaration.rs#L3086).
[Wildcards](../../src/verify/declaration.rs#L3075) are handled separately.
[Quantified checks](../../src/verify/heap/quantified_permissions.rs#L117)
cover each arm. [Monotone sum proofs](../../src/verify/heap/algebra/perm.rs#L218)
depend on non-negativity.

#### `NO-JOIN-IN-CERT-WALK`

Join, sum and write never run in a certificate walk, and chunks there are
unconditional.

- **Established** — [`value.rs`](../../src/verify/heap/value.rs#L122).
- **Relied on** — [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L48), [write and join](../../src/verify/heap/value.rs#L140).

#### `INJECTIVITY-BEFORE-INVERSE`

[Check injectivity](../../src/verify/heap/quantified_permissions.rs#L138)
before [assuming an inverse](../../src/verify/heap/quantified_permissions.rs#L258).
An inverse for a non-injective receiver could make a proof vacuous.
A [grafted slot](../../src/verify/declaration.rs#L1027) can instead use
[`QpCheck::Established`](../../src/verify/heap/interface.rs#L198), relying
on the resource walk for the check.

### Internal invariants

#### `PRESENCE-GATES-AMOUNT`

A chunk's amount means nothing without its presence cube. Every reader goes
through `gated_perm` / `perm_under`. Reading the bare amount would report a
conditionally held chunk as fully held.

- **Established** — module doc of [`holder.rs`](../../src/verify/heap/holder.rs#L4).
- **Read through** — [`gated_perm`](../../src/verify/heap/holder.rs#L304) and [`perm_under`](../../src/verify/heap/holder.rs#L311).

#### `CONSOLIDATE-BEFORE-PAIRING`

Groups are not kept consolidated. Anything that pairs chunks by address class
must consolidate first.

- **Established** — `consolidate_kind` in [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L347).
- **Relied on** — the `chunk_canon` assert in [`mod.rs`](../../src/verify/heap/mod.rs#L882) and [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L41).

#### `STALE-VALUE-ONLY-UNDER-POSITIVE-SHARE`

A drained chunk is dropped only when every leaf const-folds to 0. A chunk with a
residue such as `1 - ite(b,1,0)` stays with its old value, and that value is used
only through `Shares`, guarded by `0 < perm`.

- **Established** — [`view.rs`](../../src/verify/heap/view.rs#L17), `is_emptied` in [`holder.rs`](../../src/verify/heap/holder.rs#L398).
- **Relied on** — `value_at` in [`view.rs`](../../src/verify/heap/view.rs#L825) and `joint_value` in [`agree.rs`](../../src/verify/heap/agree.rs#L62).

#### `LOCATION-AXIOMS-GATED`

After every produce and join, the bound axiom (`cube ∧ arm ⇒ leaf ≤ bound`) and
non-aliasing (bare `Leaf` amounts only) are assumed, each gated by region,
presence and arm.

- **Established** — `assume_location_axioms` in [`produce.rs`](../../src/verify/heap/algebra/produce.rs#L175).

#### `SELECT-ARMS-EXCLUSIVE`

The arms of `Select` / `Gate` are mutually exclusive, so each leaf is a whole
amount on its own path. Adding to a tree distributes into the leaves.

- **Established** — [`mod.rs`](../../src/verify/heap/mod.rs#L109).
- **Relied on** — the per-leaf bound axiom and `prove_perm_leaves` in [`perm.rs`](../../src/verify/heap/algebra/perm.rs#L218).

#### `QP-ADDRESS-GATE`

`qp_perm_at` gates its answer by `e(inv(addr)) == addr`, so it is sound for *any*
inverse, even an unconstrained one.

- **Established** — [`quantified_permissions.rs`](../../src/verify/heap/quantified_permissions.rs#L864).

#### `AMOUNT-MIRRORS-QP-PERM-AT`

`amount::Builder::set_amount` must produce exactly the same amount as
`qp_perm_at`, because agreement and spread facts are conditioned on it.
`HELIUM_CHECK_AMOUNTS` checks this at runtime.

- **Established** — [`amount.rs`](../../src/verify/heap/amount.rs#L23).

#### `TAKEN-APPEND-ONLY`

Copies of one quantified set share their `origin` and a common prefix of debits.
A join keeps the shared prefix and gates each arm's suffix.

- **Established** — [`holder.rs`](../../src/verify/heap/holder.rs#L470).
- **Relied on** — [`combine.rs`](../../src/verify/heap/algebra/combine.rs#L154).

#### `AGREE-BEFORE-TAKE`

Before a holder gives up its share, its value is tied to every other holder's,
so the location's value survives the take.

- **Established** — [`interface.rs`](../../src/verify/heap/interface.rs#L410), `hand_over` at [`interface.rs`](../../src/verify/heap/interface.rs#L689).

#### `WILDCARD-BY-PROVENANCE`

Whether an amount is a wildcard is decided by the `Leaf.wild` flag, never by what
its e-class contains.

- **Established** — [`mod.rs`](../../src/verify/heap/mod.rs#L158).

## Shortcuts

A read can be expensive even when there is enough permission. Helium may
need to find aliases, reconcile their values and prove the total share
positive. The first shortcuts below remove those costs when one chunk or an
earlier proof already suffices.

| Shortcut | What it saves or gives up |
|---|---|
| [Sole chunk](../../src/verify/heap/view.rs#L156) and [known positivity](../../src/verify/heap/view.rs#L99) | Avoid combining multiple values or rechecking a framing proof. |
| [Literal comparisons](../../src/verify/heap/algebra/perm.rs#L320) and [structural signs](../../src/verify/heap/algebra/perm.rs#L142) | Decide easy leaves before invoking the prover. |
| [Wildcard flag](../../src/verify/heap/holder.rs#L188) and [amount memo](../../src/verify/heap/amount.rs#L105) | Skip wildcard handling when absent and reuse constructed amount terms. |
| [Alias partners](../../src/verify/heap/algebra/lookup.rs#L138) | Reuse [scratch](../../src/verify/context/prove.rs#L856) when the path matches the block cube. |
| [Zero demand](../../src/verify/heap/algebra/consume.rs#L66) | Avoid repeating a probe on unchanged facts. |
| [Partial sums](../../src/verify/heap/algebra/perm.rs#L305) and [bare leaves](../../src/verify/heap/algebra/produce.rs#L255) | Limit solver effort or which disequalities are available. These choices can cost proofs. |

## Open questions

- [Set merging](../../src/verify/heap/algebra/combine.rs#L166) describes
  sets as never dropped. [`take_from_qp`](../../src/verify/heap/quantified_permissions.rs#L1140)
  can remove an emptied set. Does the prefix argument cover an origin
  missing on just one arm?
- [`union_heaps`](../../src/verify/heap/algebra/combine.rs#L246) omits the
  location axioms that [produce](../../src/verify/heap/algebra/produce.rs#L412)
  and [merge](../../src/verify/heap/algebra/combine.rs#L117) assume.
  Are the existing facts sufficient after restoring a loop frame?

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · **Heap** · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
