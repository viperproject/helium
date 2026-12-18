[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# Driver, unit walks and certificates

A method caller depends on the callee’s contract resources, so it can be
checked before the callee’s body. For a function call, the driver decides
**which definitions reach later units**. The [function rules](instances.md)
decide **when a particular call can use them**.

[Schedule](#scheduling) · [Unit walk](#one-unit) · [Definitions](#what-a-caller-gets) · [Contracts](#contract-invariants) · [Internal rules](#internal-invariants)

## Driver

| Boundary | What to know |
|---|---|
| **Interface** | [`verify(program, config)`](../../src/verify/mod.rs#L43) takes analyzed VMIR and returns a name and success or error per result. [`verify_with_stats`](../../src/verify/mod.rs#L51) adds timings and counters. |
| **Owned state** | Run-wide registry, published definitions, failed-member set and per-unit results. |
| **Decisions** | How to partition the schedule, propagate skips and export definitions after a recursive batch. |
| **Contract** | [Functions before methods](#functions-before-methods), [one registry per run](#one-registry-per-run) and [no certificate on failure](#failed-member-no-certificate). See the [batch caveat](#open-questions). |
| **Internal rules** | [Propagate skips transitively](#dependents-skipped) by adding skipped groups to `unproven`. |
| **Dependencies** | [VMIR order](translate-vmir.md#vmir-analysis), [unit walker](#unit-walker) and [shared definitions](#registry-and-certificates). |
| **Helpers** | The [dependency check](../../src/verify/mod.rs#L209) tests external dependencies against `unproven`. |

## Unit walker

| Boundary | What to know |
|---|---|
| **Interface** | Given a declaration, its environment, available definitions and the registry, [`verify_method`](../../src/verify/declaration.rs#L2489) returns success, [`verify_resource`](../../src/verify/declaration.rs#L2616) a resource definition and [`verify_function`](../../src/verify/declaration.rs#L2728) an optional function definition. Each can return `VerifyError`. Result reporting for abstract functions [depends on the group](#open-questions). |
| **Owned state** | Per-walk bindings for values and heaps, the current block and any recipe under construction. |
| **Decisions** | Where a VMIR instruction needs a proof, how to retrieve a heap and when to mirror a step into a recipe. |
| **Contract** | Check [non-negative amounts](heap.md#amounts-non-negative), restore [instruction guards](translate-vmir.md#pc-is-delta), restrict [footprint reads](#footprint-only-reads) and treat [axioms as trusted](#axioms-trusted). |
| **Internal rules** | [Isolate quantifier checks](#forall-wd-isolated) from the live graph and pause recording during them. |
| **Dependencies** | [VMIR](translate-vmir.md), [heap](heap.md), [prover](prover.md) and [definitions](#registry-and-certificates). |
| **Helpers** | The evaluator collects path literals and resolves heap references. Origin information attributes queries to source constructs. |

## Registry and certificates

| Boundary | What to know |
|---|---|
| **Interface** | [`FuncRegistry::new(program)`](../../src/verify/func_registry.rs#L202) allocates run-wide symbols. [`limited`](../../src/verify/func_registry.rs#L405) and [`fn_pre_token`](../../src/verify/func_registry.rs#L422) look up function variants. [`RecipeBuilder`](../../src/verify/cert.rs#L278) records steps for definitions. [`BodyRecipe::build`](../../src/verify/cert.rs#L163) replays them. |
| **Owned state** | Run-wide symbol mappings and the [cached axiom base](../../src/verify/func_registry.rs#L172). The driver holds the resulting definitions. |
| **Decisions** | How to allocate limited twins and precondition tokens, record a footprint and substitute actual arguments into a recipe. |
| **Contract** | [Stable function IDs](#one-registry-per-run), [term-only transfer](#certs-add-only), [no exported precondition](#assume-not-recorded) and [the source of postconditions](#ensures-only-export). |
| **Internal rules** | Limited twins have no unfold rule. A resource definition pairs its footprint with a body Boolean. |
| **Dependencies** | The registry records [symbol roles](../../src/verify/func_registry.rs#L745). Recipes feed [function actions](instances.md#function-applications) and resource grafting. |
| **Helpers** | `RecipeBuilder` records the walk. The [quantifier table](../../src/verify/heap/amount.rs#L760) can grow during verification. |

## Scheduling

`verify_with_stats` in [`verify/mod.rs`](../../src/verify/mod.rs#L51).

```mermaid
flowchart TD
    order["Order groups • methods last"] --> check{"Unproven dependency?"}
    check -- "yes" --> skip["Skip group and mark it unproven"]
    check -- "no" --> kind{"Which kind?"}
    kind -- "resource" --> res["Check footprint and body"]
    kind -- "function" --> fn["Check function or recursive batch"]
    kind -- "method" --> met["Check blocks"]
    res -- "success" --> cert[("Resource definitions")]
    fn -- "successful definitions" --> fc[("Function definitions")]
    met --> result["Method result"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class cert,fc state
```

The [driver](../../src/verify/mod.rs#L99) repeats this decision for each
group, recording failures in `unproven`. A dependency check ignores members
of the same group.

### Recursive batches

A [recursive batch](../../src/verify/mod.rs#L117) contains several functions
or one with a self-edge. [Analysis](translate-vmir.md#scc-dependency-first)
guarantees that every member is a function. [Batch setup](../../src/verify/declaration.rs#L2876)
relies on that guarantee.

1. **Once per group**, the [driver](../../src/verify/mod.rs#L119) calls
   [`RecursiveScc::publish`](../../src/verify/declaration.rs#L2866).
   It builds the group’s postconditions from the members’
   [`ensures` clauses](../../src/verify/declaration.rs#L2878).
2. **For each body**, the walker [installs those postconditions](../../src/verify/declaration.rs#L2786)
   in the member’s graph, including the member’s own postcondition.
   Calls can use the
   [token-guarded postconditions](instances.md#function-applications)
   without [unfolding a sibling’s body](#batch-no-self-unfold).
3. **After the batch**, the driver [adds successful definitions to `fn_certs`](../../src/verify/mod.rs#L154)
   for later units. [Failures](../../src/verify/mod.rs#L147) are recorded
   as each member runs. A sibling’s proof can still rely on a failed
   member’s postcondition. See the [partial failure example](#open-questions).

## One unit

[`unit_context`](../../src/verify/declaration.rs#L1893) starts with a clone
of the [axiom base](../../src/verify/context/mod.rs#L140) cached on the
registry. [Program setup](../../src/verify/declaration.rs#L1941) handles
axioms and [address injectivity](../../src/verify/declaration.rs#L2023).
[Unit setup](../../src/verify/declaration.rs#L2032) adds the available
function definitions as rows. Each walk can then assume its own
preconditions without transferring those assumptions to the next unit.

The walker binds VMIR temporaries to symbolic values and heaps. An
instruction may call the [heap](heap.md), submit a [guarded goal](prover.md)
or record a recipe step. A heap operation can itself ask the prover about
an alias or permission amount.

| Unit kind | Walk | Exports |
|---|---|---|
| Method | Blocks in topological order, with join and body phases | No certificate |
| Function | Straight-line instructions | An optional function definition, [compiled at publication](../../src/verify/rewrite/function.rs#L126) |
| Resource | Straight-line instructions with footprint recording | A resource definition containing footprint slots and a Boolean |

### What a caller gets

The code calls a certificate a [definition](../../src/verify/cert.rs#L1).
[`certs`](../../src/verify/mod.rs#L78) supplies resource recipes to
[`walk_footprint`](../../src/verify/declaration.rs#L636). Replaying one
substitutes actual arguments and can [release guarded tokens](instances.md#recipe-replay).
[`fn_certs`](../../src/verify/mod.rs#L86) holds published definitions.
[Installing them](../../src/verify/rewrite/function.rs#L243) gives the
existing egglog rules data for this unit.

Two symbols control different parts of a function call.

| Symbol | Question | Effect |
|---|---|---|
| [Limited twin `f'`](../../src/verify/func_registry.rs#L405) | How far can a recursive definition unfold? | Calls within the recursive group use an uninterpreted twin, which has no unfold rule. The twin rule relates `f(x)` to `f'(x)`. |
| [Token `f%pre(args)`](../../src/verify/rewrite/function.rs#L80) | Which facts may this call use? | The definition and postcondition hold under this token. Even a [limited call’s postcondition](../../src/verify/rewrite/function.rs#L104) needs the token. |

For the instruction path, start at [`walk_body`](../../src/verify/declaration.rs#L2384),
then follow [obligations](../../src/verify/declaration.rs#L3034),
[guard collection](../../src/verify/eval.rs#L741) and
[resource operations](../../src/verify/declaration.rs#L1340).
The [worked example](walkthrough.md) follows a particular contract through
those steps.

## Invariants

[View all invariants by boundary](invariants.md)

### Contract invariants

#### `FAILED-MEMBER-NO-CERTIFICATE`

A failed function gets no entry of its own in `fn_certs`
([batch](../../src/verify/mod.rs#L143), [individual](../../src/verify/mod.rs#L185)).
This guarantee is local. [Token creation](../../src/verify/eval.rs#L916)
also allows calls inside the current group. A sibling’s proof may therefore
rely on a failed member’s postcondition. See [open questions](#open-questions).

#### `BATCH-NO-SELF-UNFOLD`

[Intra-group calls](../../src/verify/eval.rs#L942) use the limited twin.
[Installation](../../src/verify/rewrite/function.rs#L249) gives that symbol
no unfolding. This limits expansion during verification. The
[batch protocol](../../src/verify/declaration.rs#L2779) does not prove
termination of the Viper functions.

#### `FUNCTIONS-BEFORE-METHODS`

The [schedule](../../src/verify/mod.rs#L64) puts every non-method group
before any method group. Method walks therefore see the completed set of
[exported definitions](../../src/verify/declaration.rs#L2079).

#### `CERTS-ADD-ONLY`

A certificate is a recipe of terms that the caller rebuilds. It carries no
e-classes, so merges made while verifying the body (including the body's own
precondition) never reach a caller.

- **Established** — module doc of [`cert.rs`](../../src/verify/cert.rs#L1).
- **Relied on** — grafting in `walk_footprint` ([`declaration.rs`](../../src/verify/declaration.rs#L636)) and [function actions](instances.md#function-applications).

#### `ASSUME-NOT-RECORDED`

An `Assume` adds nothing to the recipe, so a function's own `requires` stays out
of its certificate. At a call site, the facts are gated by the `f%pre` token
instead.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L498).

#### `ENSURES-ONLY-EXPORT`

An `assert` in a body exports nothing. The post fact comes from `ensures`. The body recipe separately supplies the definitional equality.

- **Established** — [assertion handling](../../src/verify/declaration.rs#L536) and [`post_fact`](../../src/verify/declaration.rs#L2904).

#### `FOOTPRINT-ONLY-READS`

In a certificate walk, every heap read must resolve to a chunk that has a
recipe. Otherwise the walk fails with `Unimplemented`. A certificate never
refers to a value outside its footprint.

- **Established** — [`eval.rs`](../../src/verify/eval.rs#L863).

#### `AXIOMS-TRUSTED`

The walker skips assertions in axiom bodies and trusts their
well-definedness.

- **Established** — [`declaration.rs`](../../src/verify/declaration.rs#L1964).

#### `ONE-REGISTRY-PER-RUN`

The [driver](../../src/verify/mod.rs#L90) creates a single registry for
stable function identities. The first [`symbols()`](../../src/verify/func_registry.rs#L627)
captures the roles used by the graph. [Adding an ADT](../../src/verify/func_registry.rs#L664)
after that point panics. [Term IDs](egraph.md#graph-local-ids) remain
local to a graph.

### Internal invariants

#### `DEPENDENTS-SKIPPED`

A group that directly depends on an `unproven` member is skipped and is itself
added to `unproven`, so skipping propagates transitively.

- **Established** — [`verify/mod.rs`](../../src/verify/mod.rs#L99), [`failed_dependency`](../../src/verify/mod.rs#L209).

#### `FORALL-WD-ISOLATED`

A quantifier body's well-definedness is checked in a cloned graph with the
recipe paused, so fresh binder terms never reach the live graph or a
certificate.

- **Established** — `check_forall_wd` in [`eval.rs`](../../src/verify/eval.rs#L672) and [`with_scratch_graph`](../../src/verify/context/prove.rs#L924).

## Shortcuts

The driver reuses work at three scales. The whole run shares the cost of
saturating program axioms. Call sites reuse definitions. Successive blocks
can sometimes reuse a scratch graph. Extending any of those lifetimes means
checking which assumptions the next user is entitled to keep.

| Reuse | What it saves |
|---|---|
| [Collection selection](../../src/verify/declaration.rs#L1977) | Only used collection kinds contribute axioms to the base. |
| [Keeping scratch](../../src/verify/declaration.rs#L2536) | A suitable successor can reuse a graph with the predecessor’s guards. |
| [Dead arms](../../src/verify/declaration.rs#L2574) | A join can discard an unreachable predecessor. |
| [Framed reads](../../src/verify/eval.rs#L851) | A read can reuse the [framing proof](../../src/verify/declaration.rs#L3055) of positivity. |

## Open questions

**Should a recursive batch export definitions only if every member passes?**
On `90b0a7de` the driver still [collects individual successes](../../src/verify/mod.rs#L139).
In the example below, `a` and `b` were checked with each other’s postconditions.
`b` failed its claim that the result was at least one. `a` passed, a caller
`c` of `a` passed, and a method asserting `c(1) ≥ 1` passed even though
`c(1) = a(1) = b(0) = 0`. The run failed overall. The individual success
rows cannot be interpreted independently of that failure.

<details>
<summary>Viper input for the partial batch failure</summary>

```viper
function a(x: Int): Int
  requires x >= 0
  ensures x > 0 ==> result >= 1
{ x == 0 ? 0 : b(x - 1) }

function b(x: Int): Int
  requires x >= 0
  ensures result >= 1
{ x == 0 ? 0 : a(x - 1) }

function c(x: Int): Int
  requires x >= 1
  ensures result >= 1
{ a(x) }

method m()
{
  assert c(1) >= 1
}
```

The result rows were `FAIL b`, `OK a`, `OK c` and `OK m`.
The [dependency check](../../src/verify/mod.rs#L209) sees that `a` is
absent from `unproven` when it considers `c`.

</details>

**Which abstract functions should report a row?** The
[batch path](../../src/verify/mod.rs#L139) can report an abstract member
as successful. The [individual path](../../src/verify/mod.rs#L181) and
[skip filter](../../src/verify/mod.rs#L226) check for a body. This is
separate from eligibility for export.

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · **Driver** · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
