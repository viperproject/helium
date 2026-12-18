[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# One e-graph, two views

Consider two applications `f(a)` and `f(b)`. When `a` and `b` become equal,
egglog can discover that the two application rows now have the same key.
A heap lookup then wants the reverse direction. Given an address, which
class does it belong to now? A proof step may also want every term in
that class.

Helium keeps both directions in [`EGraph`](../../src/verify/egraph/mod.rs#L205).
**egglog** maintains tables, congruence and rule matches. **Host** keeps
the terms as built, class membership and class values close to the Rust
code that reads them. Updates can travel in either direction.

[Handles](#what-an-id-means) · [Tables](#what-a-row-means) · [Rebuild](#how-the-views-agree) · [Rules](#which-rules-run) · [Contracts](#contract-invariants) · [Internal rules](#internal-invariants)

## What an ID means

| Operation | What the caller gets |
|---|---|
| [Build a term](../../src/verify/egraph/host.rs#L547) | A class representative. A constructor may reuse an existing term, simplify an identity or fold a literal. Constructing `x == x` can return `TRUE` immediately. |
| [Read `term(id)`](../../src/verify/egraph/host.rs#L323) | The original node with its original children. A later union can make those children noncanonical. |
| [Find a representative](../../src/verify/egraph/host.rs#L283) | A direct lookup in the host’s class vector. Merging updates the displaced members and splices the two membership rings. |
| [Inspect a class](../../src/verify/egraph/mod.rs#L400) | `members` includes congruent duplicates. `class_terms` canonicalizes and deduplicates terms. |

An [`Id`](../../src/verify/egraph/mod.rs#L42) names a term in a particular
graph. [`Symbols`](../../src/verify/egraph/symbols.rs#L33) interns literals,
heads, type arguments and class values across the program. Cloning a graph
preserves its existing term IDs. The next ID in two copies can denote
different terms. This is why [scratch import](prover.md#import-raw-ids)
and [certificate replay](driver.md#certs-add-only) use different protocols.

## What a row means

[The schema](../../src/verify/egraph/tables.rs#L17) distinguishes class
columns, which track unions, from non-class columns such as symbol IDs
and generation numbers. The [merge function](../../src/verify/egraph/tables.rs#L154)
determines what a collision means.

| Table | Example or purpose | On equal keys |
|---|---|---|
| `Bin`, `Ite`, `Cast`, `Lit`, `App(n)` | `App(1)(head, types, a) → f(a)` | Union the two output classes. This is congruence. |
| [`Depth(n)`](../../src/verify/egraph/tables.rs#L44) | Same key as `App(n)` → generation of the application | Keep the [smaller generation](../../src/verify/rewrite/mod.rs#L69). |
| `Value` | Class → interned class information | Merge the two values, combining information about the same class. |
| `Field` | Projection result | Union the outputs. |
| `Wanted` | Projection demand | Keep the existing marker. |
| `Unfold`, `Post`, `Twin`, `Address` | Program facts for [function rules](instances.md#function-applications) and addresses | Keep the existing output. Conflicting definitions would need to be caught by the producer. |

[Fresh terms](../../src/verify/egraph/host.rs#L81) have no constructor row.
Their IDs can still occupy class columns. [`ensure_arity`](../../src/verify/egraph/mod.rs#L318)
creates `App(n)` and `Depth(n)` together and installs the rules for that arity.

**Two uses of generation.** To [mint a term](../../src/verify/egraph/host.rs#L448),
the host takes the maximum of the child classes’ generations and the
generation of the instance being built. A [class union](../../src/verify/egraph/host.rs#L417)
keeps the smaller class generation for future construction. A
[trigger match](instances.md#generation-follows-terms) instead reads the
depths recorded for the applications it used. Equating two results can
lower the class generation while leaving both application depths intact.

**A class value refines what is known.** A missing [`Value` row](../../src/verify/egraph/symbols.rs#L60)
means unknown. [Merging](../../src/verify/analysis.rs#L139) two sets of
possible ADT variants intersects them. An empty intersection, distinct
unique constants or incompatible literals of the same sort yield
inconsistency. By contrast, [constructing an `ite`](../../src/verify/egraph/host.rs#L583)
must allow either arm. It uses a join of their information.

## How the views agree

```mermaid
sequenceDiagram
    participant V as Verifier
    participant H as Host
    participant E as egglog
    V->>H: Build f(a), f(b) and union a with b
    H->>H: Update roots and record pending changes
    loop Flush until both sides agree
        H->>E: Stage terms, application depths, unions and values
        E->>E: Rebuild after unions
        E-->>H: Return new unions, including f(a) with f(b)
        H->>H: Merge members and values
    end
    H->>E: Install newly seen quantifier rules
    V->>E: Run Fold to stability, flushing changes
```

The diagram shows [`rebuild`](../../src/verify/egraph/mod.rs#L523) on
an otherwise unconstrained pair of applications. The host can answer
`find(a) == find(b)` immediately after the explicit union. The implied
equality of the applications may require the round trip.

1. [`Pending`](../../src/verify/egraph/host.rs#L115) pairs each new term ID
   with its generation. [`stage_pending`](../../src/verify/egraph/mod.rs#L545)
   submits the [application and depth rows together](../../src/verify/egraph/mod.rs#L553),
   then unions and class values.
2. [`sync_unions`](../../src/verify/egraph/mod.rs#L590) rebuilds when
   the egglog union log grows. It feeds displaced classes back through
   [`Host::merge`](../../src/verify/egraph/host.rs#L402). A value conflict
   can cause another union, so [`flush`](../../src/verify/egraph/mod.rs#L532)
   repeats before installing newly encountered quantifier rules.
3. Rebuild also runs `Fold`. The [host’s own absorption log](../../src/verify/egraph/host.rs#L419)
   records displaced IDs for [incremental Z3 translation](prover.md#z3).
   That log has a different consumer from the egglog log in step 2.

A [lookup](../../src/verify/egraph/host.rs#L478) between a union and a flush
can miss a term whose old key has changed. A duplicate may be allocated.
Congruence reunites the results. This is one reason to distinguish the
number of stored terms from the number of different class members after
canonicalization.

## Which rules run

[`run_phases`](../../src/verify/egraph/mod.rs#L680) gives cheaper work
priority. A change sends control back to the earlier phases. Each
[step](../../src/verify/egraph/mod.rs#L701) rebuilds the graph.

| Phase | When it runs | Work |
|---|---|---|
| `Fold` | During rebuild | [Literal and identity rules](../../src/verify/rewrite/structural.rs#L272) propagate information learned since construction. |
| `Reduce` | Both levels | Run reductions to stability. A `Reduced` request stops here. |
| `Simplify` | Full saturation | Try further structural deductions before spending work on instances. |
| `Instantiate` | Full saturation | Run instantiation and [retry blocked collection guards](instances.md#deferred-matches). |

A rule that equates two existing outputs can use the
[rule builder](../../src/verify/egraph/tables.rs#L239) directly. To build
terms a rule runs a Rust [action](../../src/verify/rewrite/structural.rs#L155).
[`run_once`](../../src/verify/egraph/mod.rs#L630) lends the host to egglog
for the duration of the run. Actions can see earlier host writes in that
run even though [table reads](../../src/verify/egraph/tables.rs#L214)
see the state at its start. This distinction matters for
[guard retries](instances.md#deferred-matches).

[Rule registration](../../src/verify/egraph/mod.rs#L305) checks
`rewrite.drop_rules`. [Configuration](../../src/config.rs#L167) validates names
against the [structural list](../../src/verify/rewrite/structural.rs#L25).
For equality, [construction](../../src/verify/egraph/host.rs#L559)
orders the operands, but a later union can reverse them. Lookup tries
both orders and [`eq-mirror`](../../src/verify/rewrite/structural.rs#L388)
relates them. Do not infer a general operand-order policy for arithmetic
from this treatment of equality.

## Invariants

### Contract invariants

#### `GRAPH-LOCAL-IDS`

[Allocation](../../src/verify/egraph/host.rs#L448) preserves the original
term for the life of this graph. After a [copy](../../src/verify/egraph/tests.rs#L97),
new IDs belong to their allocating graph. [Z3](../../src/verify/z3/mod.rs#L379)
relies on the growing term prefix and absorption log. Reset or isolate
both cursors when switching graphs.

#### `REBUILD-AFTER-BATCH`

[Context writers](../../src/verify/context/mod.rs#L244) must rebuild after
a batch before depending on congruence or folding. A constructor returns a
root and may allocate nothing. A raw ID still identifies the original term.

#### `PAIRED-APPLICATION-ROWS`

Every `Depth(n)` row must have an `App(n)` row with the same key.
[Staging](../../src/verify/egraph/mod.rs#L561) establishes this pairing.
The [quantifier action](../../src/verify/rewrite/quantifier.rs#L169)
relies on it to recover the quantifier’s class after matching its depth row.

#### `INCONSISTENT-IS-IN-GRAPH`

[Setting an inconsistent value](../../src/verify/egraph/host.rs#L429)
unions `TRUE` and `FALSE`. [Check inconsistency](../../src/verify/egraph/host.rs#L291)
separately. [`truth`](../../src/verify/egraph/mod.rs#L360) returns `None`
on an inconsistent graph.

#### `KNOWN-MERGES-LITERAL`

[Construction](../../src/verify/egraph/host.rs#L539) and the
[fold rules](../../src/verify/rewrite/structural.rs#L272) make a known
literal available through its class. This supports cheap truth tests.

### Internal invariants

#### `SAME-ROOTS-AND-VALUES`

[Host merges](../../src/verify/egraph/host.rs#L402) keep the smaller ID,
matching the backend. [The value primitive](../../src/verify/rewrite/mod.rs#L64)
and host use the same [merge operation](../../src/verify/egraph/symbols.rs#L347).
[Table defaults](../../src/verify/egraph/tables.rs#L163) leave term ID
allocation to the host. Class generations and application depths answer
[different questions](#what-a-row-means) and can diverge.

#### `SETTLED-ONLY-AFTER-CLOSURE`

[`is_settled`](../../src/verify/egraph/mod.rs#L676) checks the level and
requires an empty pending buffer. [Staging](../../src/verify/egraph/mod.rs#L549),
[unions](../../src/verify/egraph/mod.rs#L617), [rule registration](../../src/verify/egraph/mod.rs#L313)
and [row insertion](../../src/verify/egraph/mod.rs#L333) invalidate the
cached work. [Stopping on a goal](../../src/verify/egraph/mod.rs#L649)
does not certify closure. Inconsistency is terminal and can count as settled. See the [regression test](../../src/verify/egraph/tests.rs#L121).

### What bounds a run?

There is no general iteration or node budget in
[`saturate`](../../src/verify/egraph/mod.rs#L659). The
[generation limit](../../src/verify/rewrite/mod.rs#L46) constrains
quantifier instantiation. The [measurements behind the limit](../../src/verify/rewrite/mod.rs#L40)
used class generations. Counting matched terms can give greater depths.
When adding a term-producing rule, explain why it eventually stops
creating terms independently of that limit.

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · **E-graph** · [Instances](instances.md)
