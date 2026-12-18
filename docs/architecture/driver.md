<sub>[← Map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · **③ Driver** · [④ Heap](heap.md) · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · [★ Index](invariants.md)</sub>

# ③ Verify driver and unit walks

Verifies one unit at a time, in dependency order. The driver publishes **certificates**
for verified resources and functions with definitions. Later units reuse
those certificates without walking the callee’s body again.

[All modules](modules.md) · [Driver](#driver) · [Unit walker](#unit-walker) · [Registry and certificates](#registry-and-certificates) · [Contracts](#contract-invariants) · [Diagrams](#how-it-works) · [Internal rules](#internal-invariants)

## Driver

Choose which groups may run and when their definitions become available.

| Boundary | What to know |
|---|---|
| **Interface** | [`verify(program, config)`](../../src/verify/mod.rs#L43) takes analyzed VMIR and returns a name and success or error per result. [`verify_with_stats`](../../src/verify/mod.rs#L51) adds timings and counters. |
| **Owned state** | Run-wide registry, published definitions, failed-member set and per-unit results. |
| **Decisions** | How to partition the schedule, propagate skips and delay publication across a recursive batch. |
| **Contract** | [Functions before methods](#functions-before-methods), [one registry per run](#one-registry-per-run) and [no facts from a failed member](#failed-member-no-facts). See the [batch caveat](#open-questions). |
| **Internal rules** | [Propagate skips transitively](#dependents-skipped) by adding skipped groups to `unproven`. |
| **Dependencies** | [VMIR order](translate-vmir.md#vmir-analysis), [unit walker](#unit-walker) and [shared definitions](#registry-and-certificates). |
| **Helpers** | The dependency check finds an unproven member before a group starts. |

## Unit walker

Interpret one declaration. Declaration walking and expression evaluation share a verification context and a single walk over the body.

| Boundary | What to know |
|---|---|
| **Interface** | Given a declaration, its environment, available definitions and the registry, [`verify_method`](../../src/verify/declaration.rs#L2548) returns success, [`verify_resource`](../../src/verify/declaration.rs#L2684) a resource definition and [`verify_function`](../../src/verify/declaration.rs#L2805) an optional function definition. Each can return `VerifyError`. An abstract function without a contract yields no definition. |
| **Owned state** | Per-walk bindings for values and heaps, the current block and any recipe under construction. |
| **Decisions** | Where a VMIR instruction needs a proof, how to retrieve a heap and when to mirror a step into a recipe. |
| **Contract** | Check [non-negative amounts](heap.md#amounts-non-negative), restore [instruction guards](translate-vmir.md#pc-is-delta), restrict [footprint reads](#footprint-only-reads) and treat [axioms as trusted](#axioms-trusted). |
| **Internal rules** | [Isolate quantifier checks](#forall-wd-isolated) from the live graph and pause recording during them. |
| **Dependencies** | [VMIR](translate-vmir.md), [heap](heap.md), [prover](prover.md) and [definitions](#registry-and-certificates). |
| **Helpers** | The evaluator collects path literals and resolves heap references. Origin information attributes queries to source constructs. |

## Registry and certificates

Preserve the meaning of function symbols and terms across unit boundaries. The registry supplies stable identities and recipes describe how to rebuild terms.

| Boundary | What to know |
|---|---|
| **Interface** | [`FuncRegistry::new(program)`](../../src/verify/func_registry.rs#L209) allocates run-wide symbols. [`limited` and `fn_pre_token`](../../src/verify/func_registry.rs#L410) look up function variants. [`RecipeBuilder`](../../src/verify/cert.rs#L281) records steps for definitions. [`BodyRecipe::build`](../../src/verify/cert.rs#L164) replays them. |
| **Owned state** | Run-wide symbol mappings and the [cached axiom base](../../src/verify/func_registry.rs#L179). The driver holds the resulting definitions. |
| **Decisions** | How to allocate limited twins and precondition tokens, record a footprint and substitute actual arguments into a recipe. |
| **Contract** | [Stable function IDs](#one-registry-per-run), [term-only transfer](#certs-add-only), [no exported precondition](#assume-not-recorded) and [postconditions only](#ensures-only-export). |
| **Internal rules** | Limited twins have no unfold rule. A resource definition pairs its footprint with a body Boolean. |
| **Dependencies** | The registry builds [ADT rules](../../src/verify/func_registry.rs#L311). Recipes use [rewrite instructions](../../src/verify/cert.rs#L27) and are consumed by [function rules](rewrite-z3.md#function-axioms-token-gated) and resource grafting. |
| **Helpers** | `RecipeBuilder` records the walk. The quantifier table interns recipes lazily. |

## How it works

[Scheduling](#scheduling) · [One unit](#one-unit) · [Calls](#what-a-caller-gets) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Open questions](#open-questions)

**What crosses the unit boundary?** Each unit starts with its own copy of
the graph seeded by program axioms (`AxiomBase`). A callee can assume its
own precondition while checking its body. Copying that graph into a caller
would carry those assumptions along. Instead the driver exports a recipe
that rebuilds terms in the caller’s graph.

Resource recipes describe a footprint and a Boolean result. Function
recipes supply lazy unfold rules. Methods export nothing. This is why the
driver can run [methods last](#functions-before-methods) and why a failed
dependency [blocks its users](#dependents-skipped).

## Scheduling

`verify_with_stats` in [`verify/mod.rs`](../../src/verify/mod.rs#L51).

```mermaid
flowchart TD
    scc[("scc_order<br/>dependencies first")] --> split["Run every function/resource group<br/>before every method group"]
    split --> next{"Does the next group depend<br/>on a member in unproven?"}
    next -- "yes" --> skip["Report DependsOnFailed<br/>Add group to unproven"]
    next -- "no" --> kind{"Group kind"}
    kind -- "recursive functions" --> batch["Verify each member<br/>against limited twins"]
    batch --> publish["Publish only after<br/>the whole batch"] --> fncerts[("fn_certs")]
    kind -- "function" --> vf["verify_function"] --> fncerts
    kind -- "resource" --> vr["verify_resource"] --> certs[("certs")]
    kind -- "method" --> vm["verify_method<br/>No certificate"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class scc,certs,fncerts state
    classDef stop fill:#ffe4e6,stroke:#be123c,color:#4c0519
    class skip stop
```

Repeat for each group, including after a skip. An `Err` from any of the
four verification paths adds the failed member to `unproven`. Later groups
graft resource certificates from `certs` at their uses and install lazy
unfold rules from `fn_certs`. See the [recursive batch caveat](#open-questions).

## One unit

```mermaid
sequenceDiagram
    participant D as driver
    participant U as declaration.rs
    participant C as VerifyContext (⑤)
    participant H as heap (④)
    D->>U: verify_method / _function / _resource
    U->>C: new() — start from a clone of the AxiomBase
    U->>C: assume_axioms — one unfold rule per fn_certs entry
    loop each block (methods) or the straight-line body
        U->>C: begin_block(cube) — methods only
        loop each instruction
            U->>C: prove_under_pc(obligation, Effort::Obligation)
            U->>H: produce / consume / read / merge
            H->>C: prove_under_pc(…, Probe / QuantifierFree / Obligation)
            U-->>U: mirror the step into the RecipeBuilder (functions, resources)
        end
    end
    U-->>D: Ok(certificate) or Err(VerifyError)
```

| Unit kind | Walk | Exports |
|---|---|---|
| Method | Blocks in topological order, each with its own cube and scratch graph | Nothing |
| Function | Straight-line body, no blocks | `FunctionDefinition`: body recipe, `limited` twin, post fact |
| Resource (predicate, contract, loop invariant) | Straight-line body; each `acc` records a slot | `ResourceDefinition`: footprint slots + body boolean |

### What a caller gets

The code calls a certificate a [definition](../../src/verify/cert.rs#L1).
`RecipeBuilder` records how to construct terms during the verification walk.
Replaying a recipe substitutes arguments for parameters. “Add-only” describes
the transfer between graphs. When the [function rule fires](../../src/verify/rewrite/function.rs#L17),
it can still merge replayed assumptions and propagated call tokens with `true`.

Two symbols control different parts of a function call.

| Symbol | Question | Effect |
|---|---|---|
| [Limited twin `f'`](../../src/verify/func_registry.rs#L410) | How far can a recursive definition unfold? | Calls within the recursive group use an uninterpreted twin, printed as `name#lim`. The full rule relates `f(x)` to `f'(x)`. The twin has no unfold rule. |
| [Token `f%pre(args)`](../../src/verify/rewrite/function.rs#L15) | Which facts may this call use? | A checked precondition enables unfolding and the postcondition for these arguments. Even a [limited call’s postcondition](../../src/verify/rewrite/function.rs#L42) needs the token. |

## Parts

| Part | File | Role |
|---|---|---|
| Driver | [`verify/mod.rs`](../../src/verify/mod.rs) | Scheduling, certificate maps, skipping dependents |
| Unit walkers | [`verify/declaration.rs`](../../src/verify/declaration.rs) | `verify_{method,function,resource}`, `walk_body`, per-instruction obligations, footprint grafting, axioms |
| Evaluator | [`verify/eval.rs`](../../src/verify/eval.rs) | `EvalState`; evaluates pure and permission instructions; turns a pc into literals |
| Certificates | [`verify/cert.rs`](../../src/verify/cert.rs) | Recipe types and `RecipeBuilder` |
| Function registry | [`verify/func_registry.rs`](../../src/verify/func_registry.rs) | Run-wide function ids (ADTs, `f'`, `f%pre`, skolems), the quantifier table, the `AxiomBase` |
| Quantifier table | [`verify/quant.rs`](../../src/verify/quant.rs) | Interns each `forall` as a canonical recipe |
| Language | [`verify/lang.rs`](../../src/verify/lang.rs) | `Symbolic`, the e-graph node language. Booleans are `Ite`s; there are no And/Not nodes. |
| Analysis | [`verify/analysis.rs`](../../src/verify/analysis.rs) | `ConstFold`: literals, ADT variants, uniqueness, inconsistency |
| Origin | [`verify/origin.rs`](../../src/verify/origin.rs) | Attributes each query to its source construct. Diagnostic only. |

## Invariants

[View all invariants by category and status](invariants.md)

### Contract invariants

#### `FAILED-MEMBER-NO-FACTS`

A function that fails verification gets no certificate. It therefore has no
unfold or post rule, and calls to it mint no `f%pre` token.

- **Established** — the `Err` arms in [`verify/mod.rs`](../../src/verify/mod.rs#L141).
- **Relied on** — [`eval.rs`](../../src/verify/eval.rs#L920) (`fn_certs … contains_key`).

#### `BATCH-NO-SELF-UNFOLD`

Inside a recursive batch, calls to batch members go to the uninterpreted
`limited` twin `f'`, and the batch's certificates are published only after the
whole batch. No member sees its own or a sibling's unfold rule, **which is what
makes recursion terminate**.

- **Established** — [`verify/mod.rs`](../../src/verify/mod.rs#L156); [`eval.rs`](../../src/verify/eval.rs#L951).
- **Relied on** — `f'` has no unfold rule ([`func_registry.rs`](../../src/verify/func_registry.rs#L418)).

#### `FUNCTIONS-BEFORE-METHODS`

Every non-method group is verified before any method group. Every function a
unit can reference therefore already has a certificate.

- **Established** — [`verify/mod.rs`](../../src/verify/mod.rs#L66).
- **Relied on** — `assume_unit_axioms` in [`declaration.rs`](../../src/verify/declaration.rs#L2088).

#### `CERTS-ADD-ONLY`

A certificate is a recipe of terms that the caller rebuilds. It carries no
e-classes, so merges made while verifying the body (including the body's own
precondition) never reach a caller.

- **Established** — module doc of [`cert.rs`](../../src/verify/cert.rs#L1).
- **Relied on** — grafting in `walk_footprint` ([`declaration.rs`](../../src/verify/declaration.rs#L637)); `function_rule` ([⑥](rewrite-z3.md)).

#### `ASSUME-NOT-RECORDED`

An `Assume` adds nothing to the recipe, so a function's own `requires` stays out
of its certificate. At a call site, the facts are gated by the `f%pre` token
instead.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L499).

#### `ENSURES-ONLY-EXPORT`

An `assert` in a body exports nothing. A function's only exported fact is its
post fact, built from the `ensures`.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L535), `post_fact` at [`#L2967`](../../src/verify/declaration.rs#L2967).

#### `FOOTPRINT-ONLY-READS`

In a certificate walk, every heap read must resolve to a chunk that has a
recipe; otherwise the walk fails with `Unimplemented`. A certificate never
refers to a value outside its footprint.

- **Established** — [`eval.rs`](../../src/verify/eval.rs#L862).

#### `AXIOMS-TRUSTED`

`assert`s in axiom bodies are skipped: axioms are not checked for
well-definedness.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L2011).

#### `ONE-REGISTRY-PER-RUN`

There is one `FuncRegistry` per run, so function ids stay the same when
certificates are grafted between units. E-graph ids are per unit; only function
ids and recipe ids cross unit boundaries.

- **Established** — [`verify/mod.rs`](../../src/verify/mod.rs#L90).

### Internal invariants

#### `DEPENDENTS-SKIPPED`

A group that directly depends on an `unproven` member is skipped and is itself
added to `unproven`, so skipping propagates transitively.

- **Established** — [`verify/mod.rs`](../../src/verify/mod.rs#L102), `failed_dependency` at [`#L211`](../../src/verify/mod.rs#L211).

#### `FORALL-WD-ISOLATED`

A quantifier body's well-definedness is checked in a cloned graph with the
recipe paused, so fresh binder terms never reach the live graph or a
certificate.

- **Established** — `check_forall_wd` in [`eval.rs`](../../src/verify/eval.rs#L671); `with_scratch_graph` ([⑤](prover.md)).

## Shortcuts

The driver reuses work at three scales. The whole run shares the cost of
saturating program axioms. Call sites reuse definitions. Successive blocks
can sometimes reuse a scratch graph. Extending any of those lifetimes means
checking which assumptions the next user is entitled to keep.

| Shortcut | Where | What it skips | Can change a verdict? |
|---|---|---|---|
| `AxiomBase` reuse | [`declaration.rs`](../../src/verify/declaration.rs#L1929) | Re-assuming and re-saturating the program axioms per unit | No (the facts follow from the axioms) |
| Function certificates as lazy unfold rules | [`declaration.rs`](../../src/verify/declaration.rs#L2079) | Re-walking callee bodies | No |
| Resource certificate grafting | [`declaration.rs`](../../src/verify/declaration.rs#L637) | Re-verifying predicate and contract bodies at each use | No |
| Keeping the scratch for the next block | [`declaration.rs`](../../src/verify/declaration.rs#L2604) | Rebuilding the scratch for a block's single in-line successor | Completeness only (a long-lived scratch can miss proofs a fresh one finds) |
| Dead-block tagging | [`declaration.rs`](../../src/verify/declaration.rs#L2647) | Obligations in unreachable blocks; merging dead arms | Precision only (vacuous truths are sound) |
| `relate_call_snapshot` | [`declaration.rs`](../../src/verify/declaration.rs#L1511) | — (adds facts relating a call's snapshot to earlier calls) | Completeness only |
| Collection axioms only for used kinds | [`declaration.rs`](../../src/verify/declaration.rs#L2025) | Axioms for collection kinds the program never uses | Completeness only, if detection were wrong |
| `framed_read` | [`eval.rs`](../../src/verify/eval.rs#L83) | Re-deciding positivity right after a read's framing obligation | No |

## Open questions

- **A failed batch member does not stop its siblings' certificates.** In a
  recursive batch, if one member fails, the siblings' certificates are still
  published ([`verify/mod.rs`](../../src/verify/mod.rs#L141)), although they
  were proven assuming the failed member's postcondition. Their dependents are
  then verified, not skipped. The run still reports the failure, so the overall
  verdict is unaffected, but this contradicts `FAILED-MEMBER-NO-FACTS` in
  spirit. Decide whether a batch should fail as a whole.

- **Similar names:** `DependencyFailed` (a missing certificate during
  grafting) and `DependsOnFailed` (the driver's skip) are different errors.

- **Stale comments:** [`quant.rs`](../../src/verify/quant.rs#L12) says the
  quantifier table is frozen before any unit runs, but recipes are interned
  lazily. `verify_method` mentions "Stage 3/4".
