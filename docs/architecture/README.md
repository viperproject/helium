# Helium architecture

Helium verifies Viper by symbolic execution. Three things are tracked
separately for every instruction. **VMIR** supplies the guards that say which
paths reach it. The **symbolic heap** accounts for the locations it can use,
as shares and values. The **prover** derives what follows from the facts on
those paths, using an e-graph backed by egglog, and can call Z3.

**[Walk through a call](walkthrough.md)** · [Module boundaries](modules.md) · [Invariant index](invariants.md)

## From source to a proof

The [front end](front-end.md) hands a typed tree to [translation](translate-vmir.md).
VMIR analysis groups declarations by dependency. The [driver](driver.md)
schedules those groups and makes verified definitions available to later
walks. Inside one unit, requests flow from the walker to the heap and prover.

GitHub can't follow links inside a diagram, so open a part from the table
below it. The numbers match the boxes.

```mermaid
flowchart TD
    vpr[/".vpr file"/] --> fe["① Front end<br/>parse · resolve · typecheck"]
    fe -- "typed program" --> tr["② Translation + VMIR<br/>blocks, guards, dependency groups"]
    tr -- "analyzed program" --> dr["③ Driver<br/>schedules units, publishes certificates"]
    dr -- "one unit at a time" --> walk
    dr --> out[/"OK · FAIL · SKIP · UNSUPPORTED"/]
    subgraph unit["Verifying one unit"]
        walk["③ Unit walker"] -- "read or transfer shares" --> heap["④ Symbolic heap"]
        walk -- "guarded goal" --> prover["⑤ Prover"]
        heap -- "permission and alias queries" --> prover
        prover -- "derive equalities" --> eg["⑥ E-graph<br/>Helium terms + egglog tables"]
        prover -- "check remaining goals" --> z3["⑤ Z3"]
        inst["⑦ Quantifiers + functions"] -- "compiled triggers,<br/>gated facts" --> eg
    end
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class heap,eg state
```

| # | Part | What it does |
|---|---|---|
| ① | [Front end](front-end.md) | Parses, resolves and typechecks the file one declaration unit at a time. A bad declaration rejects only itself and its dependents. |
| ② | [Translation and VMIR](translate-vmir.md) | Lowers the typed tree to blocks with explicit heaps and guards, and orders declarations by dependency. An instruction stores only the guards beyond its block's. |
| ③ | [Driver and certificates](driver.md) | Verifies units in dependency order, with methods last. A verified function or resource is published as a certificate that later units reuse instead of its body. |
| ④ | [Symbolic heap](heap.md) | Tracks which locations a path holds, with how much permission and which value, and merges the heaps of two branches at a join. |
| ⑤ | [Prover and Z3](prover.md) | Answers guarded goals, trying cheap e-graph checks first and Z3 last. The caller's effort level bounds how far it goes. |
| ⑥ | [E-graph](egraph.md) | Holds a unit's facts in egglog's tables, next to Helium's own view of the terms and their classes. |
| ⑦ | [Quantifiers and functions](instances.md) | Compiles quantifier triggers to egglog queries. Instances and function facts are released only behind their guards. |

## Inside the e-graph

The verifier often starts with a term and asks what else belongs to its
class. The [host](egraph.md#what-an-id-means) makes that lookup cheap.
Rules start from a pattern and need all matching combinations of terms.
[egglog tables](egraph.md#what-a-row-means) support those joins and merge
class information when keys coincide. [Rebuild](egraph.md#how-the-views-agree)
brings the two views back into agreement.

A trigger illustrates why both views matter. If `f(a)` matches the
trigger of `Q = ∀x. {f(x)} g(x)`, the query finds the binding `x = a`.
Within the [generation bound](instances.md#deferred-matches), Helium builds
[the conditional fact](instances.md#from-a-trigger-to-a-query)
`Q ⇒ g(a)`. Only when the graph knows `Q` is true can that implication
establish `g(a)`.

## Three ways to read the map

- **Follow one value.** In the [worked example](walkthrough.md#two-snapshots),
  the caller writes a field before handing it to a method. Compare the
  [two contract resources](translate-vmir.md#the-shape-of-vmir) with the
  [value selected at the join](heap.md#join-at-a-control-flow-merge).
- **Follow one guard.** Start with the [instruction’s extra literals](translate-vmir.md#pc-is-delta).
  Compare a [conditionally owned share](heap.md#presence-gates-amount) with
  a [fact proved inside a block](prover.md#cube-guarded-export). Each has
  a condition that must survive when the paths rejoin.
- **Change an interface.** Use the [boundary map](modules.md) to find both
  sides of a dependency. The [invariant index](invariants.md) separates
  obligations that callers share from rules a module can enforce locally.
  [Open questions](modules.md#where-the-boundaries-leak) include concrete
  checks for proposed changes.

## Vocabulary

| Term | Meaning here |
|---|---|
| [Unit](driver.md#one-unit) | A method, function or resource walked by the verifier. Method contracts are resources. [Loop invariants](translate-vmir.md#how-a-loop-becomes-acyclic) lower inline. |
| [Certificate](driver.md#what-a-caller-gets) | A reusable definition. A recipe tells a later unit how to construct terms with its own arguments. |
| [Cube](translate-vmir.md#guards-on-an-instruction) | A conjunction of signed literals. An empty cube is true. A body instruction adds its own guards to the block cube. |
| [Region and presence](heap.md#region-and-presence) | The region says where the heap applies. Presence narrows that region for one holder. |
| [Live graph and scratch](prover.md) | The graph shared within a unit and a working copy that may assume additional guards. |
| [Effort](prover.md#effort) | The caller’s limit on how far to pursue a proof. |

Source references track `90b0a7de`. Links follow the
branch, so use the named symbols to find definitions after code moves.

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
