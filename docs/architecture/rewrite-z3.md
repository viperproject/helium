<sub>[← Map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · [③ Driver](driver.md) · [④ Heap](heap.md) · [⑤ Prover](prover.md) · **⑥ Rewriting + Z3** · [★ Index](invariants.md)</sub>

# ⑥ Rewriting and Z3

Helium first tries to prove goals by rewriting terms in the e-graph.
Z3 is the prover’s last tier.

[All modules](modules.md) · [Rewrite rules](#rewrite-rules) · [Z3 solver](#z3-solver) · [Contracts](#contract-invariants) · [Diagrams](#how-it-works) · [Internal rules](#internal-invariants)

## Rewrite rules

Derive equalities from the terms and facts available in the current graph.

| Boundary | What to know |
|---|---|
| **Interface** | The context calls [`rules(config)`](../../src/verify/rewrite/mod.rs#L175) and [`reduce_rules`](../../src/verify/rewrite/mod.rs#L206) for rule lists. [`function_rule`](../../src/verify/rewrite/function.rs#L467) takes a definition and token. [`forall_rule`](../../src/verify/rewrite/forall.rs#L868) uses the recipe table. |
| **Owned state** | Rule definitions, match indexes and memoized applications. The prover selects the graph and drives the run. |
| **Decisions** | How to queue new terms, select candidate classes and avoid repeated instantiation. |
| **Contract** | Respect [function tokens](#function-axioms-token-gated), [literal sorts](#sorted-rule-literals) and [recipe assumptions](#assume-steps-unguarded). The last remains unconfirmed. |
| **Internal rules** | [Gate instances](#forall-instances-gated) and [recheck bucket matches](#bucket-rules-recheck-searcher). |
| **Dependencies** | [Function definitions](driver.md#registry-and-certificates), quantifier recipes, graph analysis and the rule runner. |
| **Helpers** | Queue rules match new nodes. Recipe replay constructs instance terms. Memo overlays scope cached results. |

## Z3 solver

Check the remaining goals against an incremental encoding of live facts.

| Boundary | What to know |
|---|---|
| **Interface** | The [prover](../../src/verify/context/prove.rs#L738) calls [`sync_facts`](../../src/verify/z3/mod.rs#L378), builds the goal and pc, then checks assumptions. Only `unsat` proves the goal. `fork_solver` isolates the retry. [Scratch scopes](../../src/verify/z3/mod.rs#L206) isolate temporary facts. |
| **Owned state** | Translator, persistent solver assertions, temporary solver scopes and failed-query memo. |
| **Decisions** | How to sync new facts, fork for program quantifiers and reuse prior failures. |
| **Contract** | The prover supplies the live graph and full guards. Respect the [effort limit](prover.md#z3-and-the-effort-limit) and [clone lifetime](prover.md#throwaway-ids-dont-leak). |
| **Internal rules** | [Reset failed queries](#failed-z3-memo-only-completeness) when facts change or a scratch scope begins. |
| **Dependencies** | The live e-graph, program and collection axioms, [rewrite recipe types](../../src/verify/z3/mod.rs#L1125) and Z3. |
| **Helpers** | Fact synchronization translates new nodes and merges. A solver fork isolates the quantified retry. |

## How it works

[Rules](#where-the-rules-come-from) · [Quantifiers](#quantifier-instantiation) · [Z3](#z3-backend) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Open questions](#open-questions)

**Why have two ways to prove a goal?** Rewriting adds equalities to a
graph that can answer many queries. A cheap reduction runs only a subset
of the rules. Saturation tries the full set, but even that run has a node
and iteration budget. A missing equality can simply mean the search stopped.

When [effort permits](prover.md#z3-and-the-effort-limit), Z3 gets the live
facts and the path condition. The solver can reuse previously translated
facts across queries. A separate retry brings in program quantifiers, so
a goal that succeeds on the first attempt avoids that cost.

## Where the rules come from

```mermaid
flowchart LR
    subgraph STATIC["Static, the same for every unit"]
        sr["static_rules<br/>42 named: arithmetic, ite,<br/>equality, disequality"]
        red["static_reduce<br/>ite-reduce only"]
    end
    subgraph REG["Minted by FuncRegistry, grows during the run"]
        adt["ADT rules<br/>is · proj · accessor · variant-narrow"]
    end
    subgraph UNIT["Per unit: axiom_rules"]
        fa["forall-instantiate<br/>one rule for every quantifier"]
        inj["address-injectivity"]
        fr["function_rule per fn_certs entry<br/>unfold behind the f%pre token"]
        pr["post rules<br/>recursive batches"]
    end
    builtin["builtin seq / set / multiset / map axioms<br/>as quantifier recipes"] -- "assumed as Forall nodes" --> fa
    progax["program axioms"] -- "AxiomBase" --> fa
    STATIC --> sat["saturate"]
    REG --> sat
    UNIT --> sat
    red --> reduce["reduce"]
    adt --> reduce
    classDef fast fill:#fef3c7,stroke:#b45309,color:#451a03
    class reduce fast
```

| Run mode | Rules | Graph | Cached by `clean`? |
|---|---|---|---|
| `saturate` | All | Live | Yes |
| `reduce` | `static_reduce` + ADT | Live | Yes, at the `Reduce` level |
| `saturate_scratch` / `reduce_scratch` | Same sets | Block scratch | — |
| `run_probe[_until]` / `run_reduce` | Same sets; may stop once the goal holds | Throwaway clone | — |

Every run goes through `run_rules_until`
([`graph_utils.rs`](../../src/verify/context/graph_utils.rs#L46)): at most 100k
nodes and 100 iterations, with an early stop on inconsistency. Most rules are
**queue rules** ([`queued.rs`](../../src/verify/rewrite/queued.rs#L50)), matched
semi-naively against new nodes only. Four are **bucket rules** that see only the
classes their searcher matches ([`rewrite/mod.rs`](../../src/verify/rewrite/mod.rs#L69)).

## Quantifier instantiation

```mermaid
flowchart TD
    q[("Forall node<br/>merged with true")] --> trig{"trigger group<br/>matches in the graph?"}
    trig -- "no" --> wait["wait for new terms"]
    trig -- "yes" --> guard{"antecedent trigger:<br/>guard known true/false?"}
    guard -- "no" --> wait
    guard -- "yes" --> gen{"generation < 16?"}
    gen -- "no" --> stop["stop (completeness only)"]
    gen -- "yes" --> inst["add ite(forall, body, true) ≡ true<br/>memoized per instance"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class q state
    classDef stop fill:#ffe4e6,stroke:#be123c,color:#4c0519
    class wait,stop stop
    classDef out fill:#ccfbf1,stroke:#0f766e,color:#042f2e
    class inst out
```

## Z3 backend

```mermaid
sequenceDiagram
    participant P as prove_by_z3
    participant T as z3 translator
    participant S as Z3 solver (persistent)
    P->>T: sync_facts — translate new e-nodes and merges
    T->>S: assert class == node facts (incremental)
    P->>P: failed-query memo hit? (keyed by goal + sorted pc)
    P->>S: check_assumptions(¬goal, pc) without program quantifiers
    alt unsat
        S-->>P: proven
    else Obligation, and the goal needs quantifiers
        P->>S: fork_solver + program foralls, check again
    end
    P->>P: record failure in the memo (reset when the facts change)
```

Z3 sees the **live graph plus the cube**, never the scratch. Collection axioms
are asserted permanently. Program quantifiers appear only on the retry. MBQI is
off, matching Silicon's settings.

## Parts

| Part | File | Role |
|---|---|---|
| Rule setup | [`rewrite/mod.rs`](../../src/verify/rewrite/mod.rs) | Rule sets, `drop_rules`, bucket rules |
| Arithmetic | [`rewrite/arith.rs`](../../src/verify/rewrite/arith.rs) | Units, absorption, cancellation, `lt-asymmetry` |
| ite | [`rewrite/ite.rs`](../../src/verify/rewrite/ite.rs) | `ite-reduce` |
| Disequality | [`rewrite/diseq.rs`](../../src/verify/rewrite/diseq.rs) | `contra-congruence`, `distinguishing-observation`, address injectivity |
| Quantifiers | [`rewrite/forall.rs`](../../src/verify/rewrite/forall.rs) | Trigger matching, the instantiation rule, the head index |
| Function unfold | [`rewrite/function.rs`](../../src/verify/rewrite/function.rs) | `function_rule`, post rules, limited-twin frames |
| ADTs | [`rewrite/adt.rs`](../../src/verify/rewrite/adt.rs) | Constructor and tester reasoning |
| Recipes | [`rewrite/recipe.rs`](../../src/verify/rewrite/recipe.rs) | Building certificate instances into the graph |
| Queue rules | [`rewrite/queued.rs`](../../src/verify/rewrite/queued.rs), [`node_queue.rs`](../../src/verify/node_queue.rs) | Semi-naive matching |
| Memo | [`rewrite/memo.rs`](../../src/verify/rewrite/memo.rs) | Applier memo, with overlays for scratch scopes |
| Builtin axioms | [`builtin_axioms/`](../../src/verify/builtin_axioms) | Seq, set, multiset, map, value-map axioms |
| Z3 | [`z3/mod.rs`](../../src/verify/z3/mod.rs), [`z3/log.rs`](../../src/verify/z3/log.rs) | Translation, solver, failed-query memo, `HELIUM_Z3_LOG` |

## Invariants

[View all invariants by category and status](invariants.md)

### Contract invariants

#### `FUNCTION-AXIOMS-TOKEN-GATED`

A function's definitional equality and its post are released only behind its
`f%pre(args)` token. The limited-twin frame is deliberately ungated.

- **Established** — [`function.rs`](../../src/verify/rewrite/function.rs#L259).
- **Relies on** — `FAILED-MEMBER-NO-FACTS`, `ASSUME-NOT-RECORDED` ([③](driver.md)).

#### `SORTED-RULE-LITERALS`

Rules that produce literals are written once per sort. Merging literals of two
sorts into one class is a type error that makes the analysis panic.

- **Established** — [`arith.rs`](../../src/verify/rewrite/arith.rs#L135).

#### `DROP-RULES-MONOTONE`

`drop_rules` removes static rules only. Removing a rule can lose proofs, never
add wrong ones.

- **Established** — [`rewrite/mod.rs`](../../src/verify/rewrite/mod.rs#L183).

#### `ASSUME-STEPS-UNGUARDED`

When a recipe is built, its `Assume` steps are merged with `true` without
guards, including inside quantifier and unfold instances. This is sound only if
no axiom or quantifier body contains a pc-carrying `Assume`.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L2374), [`recipe.rs`](../../src/verify/rewrite/recipe.rs#L338).
- **Confidence** — medium. See [open questions](#open-questions).

### Internal invariants

#### `FORALL-INSTANCES-GATED`

Each instance is added as `ite(forall_class, body, true) ≡ true`, so a
quantifier that is present but not yet known to be true releases nothing. Z3
receives only `class == ∀…`.

- **Established** — [`forall.rs`](../../src/verify/rewrite/forall.rs#L843).

#### `BUCKET-RULES-RECHECK-SEARCHER`

A bucket rule's applier sees only classes that its searcher matches.

- **Established** — [`rewrite/mod.rs`](../../src/verify/rewrite/mod.rs#L57); tested in the same file.

#### `FAILED-Z3-MEMO-ONLY-COMPLETENESS`

A failed-query memo hit can only lose a proof. The memo is reset whenever the
facts change and on every scratch scope.

- **Established** — [`z3/mod.rs`](../../src/verify/z3/mod.rs#L63).

## Shortcuts

Queue rules and indexes reduce the cost of finding matches. A generation
limit changes which instances can be reached at all. That distinction
explains why a faster run can sometimes lose a proof.

| Shortcut | Where | What it skips | Can change a verdict? | Switch |
|---|---|---|---|---|
| Semi-naive queue rules | [`node_queue.rs`](../../src/verify/node_queue.rs) | Re-matching old nodes | No (same fixpoint, as claimed) | — |
| Applier memo | [`memo.rs`](../../src/verify/rewrite/memo.rs) | Re-instantiation | No | — |
| Head index / buckets | [`forall.rs`](../../src/verify/rewrite/forall.rs#L130) | Class scans | No | — |
| Antecedent (true/false) triggers | [`forall.rs`](../../src/verify/rewrite/forall.rs) | Instances whose guard is not known | Completeness only | `triggers.antecedent_triggers` |
| Generation limit 16 | [`forall.rs`](../../src/verify/rewrite/forall.rs#L910) | Deep instance chains | Completeness only | — |
| `distinguishing-observation` failed-scan memo | [`diseq.rs`](../../src/verify/rewrite/diseq.rs) | Rescans | Completeness only | — |
| `OBS_CACHE` | [`diseq.rs`](../../src/verify/rewrite/diseq.rs) | Parent scans | No | — |
| `lt-asymmetry` lookup-only | [`arith.rs`](../../src/verify/rewrite/arith.rs#L259) | Minting mirror terms | Completeness only | — |
| Unfold presence token + memo | [`function.rs`](../../src/verify/rewrite/function.rs#L284) | Materializing bodies | No | — |
| Incremental Z3 sync | [`z3/mod.rs`](../../src/verify/z3/mod.rs#L378) | Re-translating old facts | No | — |
| Rule ablation | [`rewrite/mod.rs`](../../src/verify/rewrite/mod.rs#L185) | Named static rules | Completeness only | `rewrite.drop_rules` |

## Open questions

- **`ASSUME-STEPS-UNGUARDED` is unconfirmed.** The translator emits pc-carrying
  assumes only in function and method bodies, but nobody has checked that none
  can reach a quantifier body. Add an assertion in `build_instance`, or a test.

- **There is no commutativity rule.** The cancellation rules spell out both
  operand orders by hand, so a new rule must do the same.
