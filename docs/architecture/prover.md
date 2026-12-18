[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# Proving a guarded goal

[`prove_under_pc(goal, pc, effort, obligation)`](../../src/verify/context/prove.rs#L117)
asks whether the goal follows from the live facts and the applicable path
guards. The [walker](../../src/verify/declaration.rs#L2419) asks about
obligations. The [heap](heap.md#consume-cheapest-rung-first) also asks
speculative questions such as whether one chunk can supply a demand.

[Search order](#the-prover-ladder) · [Effort](#effort) · [Scratch](#block-scratch) · [Z3](#z3) · [Contracts](#contract-invariants) · [Open questions](#open-questions)

## Prover and scratch

The [verification context](../../src/verify/context/mod.rs#L38) owns the
unit’s live graph and the [state between queries](../../src/verify/context/mod.rs#L110).
That includes the current cube, block status, optional scratch graph,
implication memo and Z3 translator. The [e-graph](egraph.md#which-rules-run)
owns its rules and records which level of saturation it has reached.

Suppose a block is reached under `0 < x` and `x < y`. Its scratch can
assume both guards to prove `x ≠ 0` for a division. Even if the scratch
cannot derive `0 < y`, Z3 can prove it from the same two guards. The
useful fact for the rest of the unit is `(0 < x ∧ x < y) ⇒ 0 < y`.
Recording bare `0 < y` would let another branch use a conclusion whose
premises it never established.

## The prover ladder

```mermaid
flowchart TD
    q["Guarded goal"] --> fast["Inconsistent, dead or already true?"]
    fast --> memo["Try refutation if allowed, then memo"]
    memo --> live["Saturate live graph"]
    live --> block{"Inside a block?"}
    block -- "yes" --> scr["Use scratch under its cube"]
    block -- "no" --> clone["Probe with guards as needed"]
    scr --> budget["Apply effort limit"]
    clone --> budget
    budget -- "solver allowed" --> z["Z3 with live facts and guards"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class live,scr,clone state
```

The diagram follows unresolved queries. The [first checks](../../src/verify/context/prove.rs#L128)
accept a vacuous or already true goal. A [cheap refutation](../../src/verify/context/prove.rs#L148)
can stop a speculative query inside a block with an existing scratch. A [known implication](../../src/verify/context/prove.rs#L152)
or [live saturation](../../src/verify/context/prove.rs#L166) can settle a
goal before making any path assumptions.

- **Inside a block**, [`prove_via_scratch`](../../src/verify/context/prove.rs#L398)
  tries the working graph, including reduction and saturation.
  [Refutation](../../src/verify/context/prove.rs#L281) can avoid escalation
  for eligible queries.
- **Outside a block**, if [the guards already hold](../../src/verify/context/prove.rs#L219),
  there is no need to assume them again. Otherwise the
  [clone path](../../src/verify/context/prove.rs#L234) assumes the supplied
  guards and [runs a probe](../../src/verify/context/graph_utils.rs#L35).
  This includes functions and resources.
- [`ite` decomposition](../../src/verify/context/prove.rs#L585) can peel
  `ite(c, e, true)` under `c` or `ite(c, true, e)` under `¬c` and continue with `e`. It increases
  work from rebuild to reduction to saturation as the chain stalls.
  [Refuting mode](../../src/verify/context/prove.rs#L643) can instead
  assume the goal false and seek a contradiction. Neither step requires a
  general split into two cases.

## Effort

[`Effort`](../../src/verify/context/prove.rs#L43) sets a ceiling. A negative
answer to a cheap alias query can trigger a different consumption strategy.
A negative answer to a required obligation can fail the unit.

`Probe` and `QuantifierFree` allow cheap refutation [before memo lookup](../../src/verify/context/prove.rs#L148)
and [after scratch reasoning](../../src/verify/context/prove.rs#L186).
`Obligation` skips both early exits.

| Effort | After the e-graph attempts |
|---|---|
| `Probe` | [Stop](../../src/verify/context/prove.rs#L702). |
| `QuantifierFree` | [Skip the solver](../../src/verify/context/prove.rs#L713) if the goal reaches a quantifier. Otherwise allow the first solver check only. |
| `Obligation` | Allow program quantifiers. A goal that reaches one can go [directly to the quantified check](../../src/verify/context/prove.rs#L744). |

## Block scratch

The [method walk](../../src/verify/declaration.rs#L2534) ends the previous
block before the join phase. It [begins the new block](../../src/verify/declaration.rs#L2560)
once the cube is available. The scratch is a working copy for the body.

| Event | Operation |
|---|---|
| First need | [Clone the graph and assume the cube](../../src/verify/context/scratch.rs#L60). Contradiction can mark a block dead. |
| Live change | [`add`](../../src/verify/context/mod.rs#L519) and [`union`](../../src/verify/context/mod.rs#L247) mirror updates. [Import](../../src/verify/context/scratch.rs#L163) reconstructs missing terms. It cannot replay all [direct recipe writes](modules.md#recipe-writes-and-block-scratch). |
| Success | [Restore the guards](../../src/verify/context/prove.rs#L192) before sharing a result. |
| Successor | [`begin_block`](../../src/verify/context/prove.rs#L306) can refine a retained scratch with additional literals when compatible. Otherwise a fresh one is needed. |

A [temporary graph scope](../../src/verify/context/prove.rs#L924) serves a
different purpose. For example, [quantifier well-definedness](../../src/verify/eval.rs#L698)
introduces temporary binders. The scope replaces the live graph, detaches
the block scratch and isolates [solver state](../../src/verify/z3/mod.rs#L223).
A cache keyed by graph IDs must follow that switch.

## Z3

The [solver path](../../src/verify/context/prove.rs#L692) takes the live
graph and the applicable guards. A block scratch has already assumed its
cube, so exporting it as the unit’s permanent solver state would be unsafe.

```mermaid
sequenceDiagram
    participant P as Prover
    participant T as Translator
    participant S as Persistent solver
    P->>T: Synchronize live graph
    T->>S: Assert new term equations and merges
    P->>T: Check failed-query memo
    opt No cached failure
        opt Plain check applies
            P->>S: Check guards and negated goal
            S-->>P: Result
        end
        opt Quantifiers needed or plain check insufficient, if allowed
            P->>T: Fork solver and replay facts
            T->>T: Add program quantifiers and check
            T-->>P: Result
        end
    end
```

[`sync_facts`](../../src/verify/z3/mod.rs#L379) encodes a node as an
equation between a class constant and the translated expression. It
[skips facts it cannot type](../../src/verify/z3/mod.rs#L402).
[Absorbed classes](../../src/verify/z3/mod.rs#L426) that already have a
solver constant need an equality to their current root. The solver thus
trusts equalities derived by the e-graph.

If the goal reaches a quantifier, `Obligation` skips the initial plain
check. If there are [no program quantifiers to add](../../src/verify/context/prove.rs#L767),
it can still make a plain check. For a goal without a quantifier, the
prover can try the plain check first and escalate on failure.

The persistent solver already includes [collection axioms](../../src/verify/z3/mod.rs#L574).
A [fork](../../src/verify/z3/mod.rs#L195) reasserts existing facts and
adds [program quantifiers](../../src/verify/z3/mod.rs#L598) as equations
of the form `c = (∀x. …)`. [Translation of the body](../../src/verify/z3/mod.rs#L1134)
omits function token steps. Only `unsat` for the guards and negated goal
establishes the proof. See the [observed query](walkthrough.md#what-the-verifier-did).

## Invariants

### Contract invariants

#### `PROVER-FALSE-CONSERVATIVE`

[Effort](../../src/verify/context/prove.rs#L43) may remove proof attempts.
A false return means “unproved”. A caller needs a sound fallback or must
report failure. It cannot assume the negation.

#### `GUARDED-ASSUMPTIONS-ONLY`

[Guarded assumptions](../../src/verify/context/mod.rs#L616) must preserve
every premise needed by a path-specific fact. Merging an unguarded Boolean
with true makes it available throughout the live graph.

#### `THROWAWAY-IDS-DONT-LEAK`

A [graph-local ID](egraph.md#graph-local-ids) may be reused for a different
term after [temporary reasoning](../../src/verify/context/prove.rs#L924).
The [solver](../../src/verify/z3/mod.rs#L223) isolates its state. The
[optional implication memo](#open-questions) needs separate scrutiny.

### Internal invariants

#### `CUBE-GUARDED-EXPORT`

[Block export](../../src/verify/context/prove.rs#L192) guards the result
with the block cube as well as the query’s conditions. [Recording outside
a block](../../src/verify/context/prove.rs#L527) uses the supplied guards.

#### `SCRATCH-READ-UNDER-OWN-CUBE`

[Cube matching](../../src/verify/context/prove.rs#L902) constrains reuse.
A kept graph can acquire stronger assumptions only when the next use
justifies them.

#### `IMPORT-RAW-IDS`

[Import](../../src/verify/context/scratch.rs#L163) uses original term IDs
and the prefix shared at clone time. Canonicalizing a child in a different
graph can erase the expression that import needs to reconstruct.

#### `FAILED-QUERY-MEMO`

The [failed-query memo](../../src/verify/z3/mod.rs#L63) can avoid another
solver call while facts are unchanged. A [temporary solver scope](../../src/verify/z3/mod.rs#L223) clears this cache. A hit gives up on a proof. It never
supplies a positive answer.

## Open questions

- **Can a temporary proof escape?** [`proven_imps`](../../src/verify/context/mod.rs#L110)
  sits outside the state restored by [`with_scratch_graph`](../../src/verify/context/prove.rs#L924).
  A [saved implication](../../src/verify/context/prove.rs#L527) might match an
  unrelated live ID later. This is an unconfirmed soundness risk with
  [`prover.oob_memo`](../../src/config.rs#L95), disabled by default.
  Test a successful temporary proof followed by live allocation of the same ID.
- **Should failure reuse depend on effort?** The [key](../../src/verify/context/prove.rs#L818)
  contains the goal and sorted guards. A [recorded failure](../../src/verify/context/prove.rs#L802)
  at `QuantifierFree` can therefore [suppress](../../src/verify/context/prove.rs#L727)
  a later `Obligation` retry while the facts stay unchanged. Test those
  efforts in that order with a goal that needs a program axiom.
- **Who supplies the cube?** [Instruction obligations](../../src/verify/eval.rs#L741)
  can include the block cube already, while [assertions](../../src/verify/declaration.rs#L509)
  can pass just the delta. Exporting the full cube again is logically
  harmless but can yield a [different term](../../src/verify/egraph/host.rs#L714)
  from the one used for memo lookup. A single convention would make reuse
  easier to reason about.

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · **Prover** · [E-graph](egraph.md) · [Instances](instances.md)
