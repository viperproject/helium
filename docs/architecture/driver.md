[← Architecture map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · **③ Driver** · [④ Heap](heap.md) · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · [★ Invariants](invariants.md)

# ③ Verify driver and unit walks

Verifies one unit at a time, in dependency order. Each verified function or
resource is exported as a **certificate**, and later units build on those
certificates instead of re-walking the callee's body.

## Diagram: scheduling

`verify_with_stats` in [`verify/mod.rs`](../../src/verify/mod.rs#L51).

```mermaid
flowchart TD
    scc[("scc_order<br/>dependencies first")] --> split["Run every function/resource group<br/>before every method group"]
    split --> next{"next group"}
    next --> dep{"depends on a member<br/>in unproven?"}
    dep -- "yes" --> skip["Report DependsOnFailed,<br/>add the group to unproven"]
    dep -- "no" --> kind{"group kind"}
    kind -- "recursive functions" --> batch["Verify each member against<br/>limited twins of the others"]
    batch --> publish["Publish all the batch's certificates<br/>only after the whole batch"]
    kind -- "resource" --> vr["verify_resource"] --> certs[("certs")]
    kind -- "function" --> vf["verify_function"] --> fncerts[("fn_certs")]
    publish --> fncerts
    kind -- "method" --> vm["verify_method<br/>(no certificate)"]
    vr & vf & vm & batch -- "Err" --> unproven[("unproven")]
    skip --> next
    certs -. "grafted at uses" .-> next
    fncerts -. "lazy unfold rules" .-> next
```

## Diagram: one unit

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

#### `FAILED-MEMBER-NO-FACTS`
A function that fails verification gets no certificate. It therefore has no
unfold or post rule, and calls to it mint no `f%pre` token.
- Established: the `Err` arms in [`verify/mod.rs`](../../src/verify/mod.rs#L141).
- Relied on: [`eval.rs`](../../src/verify/eval.rs#L920) (`fn_certs … contains_key`).

#### `DEPENDENTS-SKIPPED`
A group that directly depends on an `unproven` member is skipped and is itself
added to `unproven`, so skipping propagates transitively.
- Established: [`verify/mod.rs`](../../src/verify/mod.rs#L102), `failed_dependency` at [`#L211`](../../src/verify/mod.rs#L211).

#### `BATCH-NO-SELF-UNFOLD`
Inside a recursive batch, calls to batch members go to the uninterpreted
`limited` twin `f'`, and the batch's certificates are published only after the
whole batch. No member sees its own or a sibling's unfold rule, **which is what
makes recursion terminate**.
- Established: [`verify/mod.rs`](../../src/verify/mod.rs#L156); [`eval.rs`](../../src/verify/eval.rs#L951).
- Relied on: `f'` has no unfold rule ([`func_registry.rs`](../../src/verify/func_registry.rs#L418)).

#### `FUNCTIONS-BEFORE-METHODS`
Every non-method group is verified before any method group. Every function a
unit can reference therefore already has a certificate.
- Established: [`verify/mod.rs`](../../src/verify/mod.rs#L66).
- Relied on: `assume_unit_axioms` in [`declaration.rs`](../../src/verify/declaration.rs#L2088).

#### `CERTS-ADD-ONLY`
A certificate is a recipe of terms that the caller rebuilds. It carries no
e-classes, so merges made while verifying the body (including the body's own
precondition) never reach a caller.
- Established: module doc of [`cert.rs`](../../src/verify/cert.rs#L1).
- Relied on: grafting in `walk_footprint` ([`declaration.rs`](../../src/verify/declaration.rs#L637)); `function_rule` ([⑥](rewrite-z3.md)).

#### `ASSUME-NOT-RECORDED`
An `Assume` adds nothing to the recipe, so a function's own `requires` stays out
of its certificate. At a call site, the facts are gated by the `f%pre` token
instead.
- Established: [`declaration.rs`](../../src/verify/declaration.rs#L499).

#### `ENSURES-ONLY-EXPORT`
An `assert` in a body exports nothing. A function's only exported fact is its
post fact, built from the `ensures`.
- Established: [`declaration.rs`](../../src/verify/declaration.rs#L535), `post_fact` at [`#L2967`](../../src/verify/declaration.rs#L2967).

#### `FOOTPRINT-ONLY-READS`
In a certificate walk, every heap read must resolve to a chunk that has a
recipe; otherwise the walk fails with `Unimplemented`. A certificate never
refers to a value outside its footprint.
- Established: [`eval.rs`](../../src/verify/eval.rs#L862).

#### `FORALL-WD-ISOLATED`
A quantifier body's well-definedness is checked in a cloned graph with the
recipe paused, so fresh binder terms never reach the live graph or a
certificate.
- Established: `check_forall_wd` in [`eval.rs`](../../src/verify/eval.rs#L671); `with_scratch_graph` ([⑤](prover.md)).

#### `AXIOMS-TRUSTED`
`assert`s in axiom bodies are skipped: axioms are not checked for
well-definedness.
- Established: [`declaration.rs`](../../src/verify/declaration.rs#L2011).

#### `ONE-REGISTRY-PER-RUN`
There is one `FuncRegistry` per run, so function ids stay the same when
certificates are grafted between units. E-graph ids are per unit; only function
ids and recipe ids cross unit boundaries.
- Established: [`verify/mod.rs`](../../src/verify/mod.rs#L90).

## Shortcuts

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
