[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# From Viper source to a typed tree

A syntax error stops the file. A type error in one method can leave
unrelated methods available for verification. The distinction depends on
whether the pipeline can identify and remove a failing declaration.

## Front end

| Boundary | What to know |
|---|---|
| **Interface** | [`vpr_program(text)`](../../src/viper/parser.rs#L376) returns a parsed tree or syntax error. After the passes, [`typecheck_program_reporting(tree, interner, globals)`](../../src/viper/typecheck/mod.rs#L3236) consumes the interner and returns a typed tree plus named errors. The pipeline retries without failed units. |
| **Owned state** | Original parsed tree, unit names and dependencies, rejection set, per-round interner and typing environments. |
| **Decisions** | When to restart from raw identifiers, how to rewrite names and how to infer types before constructing the typed tree. |
| **Contract** | Keep [unit names stable](#unit-name-agreement), [locals unique](#locals-unique-per-method) and [pure triggers covering](#pure-forall-triggers). Respect the [file-fatal exceptions](#retry-progress). |
| **Internal rules** | Compute [units before interning](#units-before-interning). Each retry removes a newly rejected unit or ends in a file error. |
| **Dependencies** | The parser uses `peg` and typechecking uses `rusttyc`. The [pipeline](../../src/pipeline.rs#L189) coordinates retries, including errors returned by [translation](translate-vmir.md). |
| **Helpers** | The unsupported scan flags individual units. |

[Retries](#the-reject-and-retry-loop) · [Two ASTs](#the-two-asts) · [Parts](#parts) · [Invariants](#invariants) · [Diagnostics](#reading-diagnostics) · [Open questions](#open-questions)

**Retries start from the original tree.** The passes change the parsed tree in
place. Once a declaration drops out, the remaining names must be resolved
again without it. Helium keeps the original input and filters it using unit
names computed before interning. That costs another pass through translation,
but an unrelated method can still reach the verifier.

Follow a rejection through [unit naming](#unit-name-agreement) and then
[dependency ordering](translate-vmir.md#scc-dependency-first). The first
determines what survives a retry. The second orders the survivors.

## The reject-and-retry loop

[The verify binary](../../src/bin/verify.rs#L103) loads the configuration and
calls [`run_file_timed`](../../src/pipeline.rs#L130). After analysis the
[pipeline](../../src/pipeline.rs#L270) hands the program to the [driver](driver.md).

```mermaid
flowchart TD
    parse["Parse once"] --> names["Identify units and scan for unsupported features"]
    names --> filter["Filter the original tree by unit name"]
    filter --> prep["Intern • collect globals • disambiguate • expand macros"]
    prep --> tc["Typecheck and lower to the typed tree"]
    tc --> tr["Translate to VMIR"]
    tr --> ok["Analyze and verify"]
    prep -. "disambiguation errors" .-> reject["Reject units and dependents"]
    tc -. "named errors" .-> reject
    tr -. "named errors" .-> reject
    reject -- "new rejection" --> filter
    classDef retry fill:#fef3c7,stroke:#b45309,color:#451a03
    class reject retry
```

A retry must reject at least one new unit. If a stage reports errors but the
rejection set cannot grow, the pipeline returns a file error.

## Parts

| Part | File | Role |
|---|---|---|
| Parser | [`viper/parser.rs`](../../src/viper/parser.rs) | `peg` grammar. Some unsupported syntax is represented by an `Unsupported` node. |
| Units | [`viper/units.rs`](../../src/viper/units.rs) | Groups declarations into units and records what each provides and uses |
| Unsupported scan | [`viper/unsupported.rs`](../../src/viper/unsupported.rs) | Marks units using `exists`, `forperm`, wands, `epsilon`, imports, … |
| Passes | [`viper/parsed/passes/`](../../src/viper/parsed/passes) | Interning, disambiguation, macro expansion. All rewrite the parsed AST **in place**. |
| Globals | [`viper/globals.rs`](../../src/viper/globals.rs) | Global symbol table and Silver's duplicate-name rules |
| Typecheck | [`viper/typecheck/mod.rs`](../../src/viper/typecheck/mod.rs) | `rusttyc` inference, then lowering to the typed AST |
| Typed AST | [`viper/typed/ast.rs`](../../src/viper/typed/ast.rs) | A second, separate AST. Its types say what each context may contain (heap reads, `old`, `perm`). |
| Driver | [`pipeline.rs`](../../src/pipeline.rs) | The loop above, and the result rows |

### The two ASTs

The passes rewrite a working copy of the parsed tree in place. Interning
changes identifiers, expansion removes macros and inference fills in
`Exp.ty`. Lowering then builds a separate typed tree that owns the interner.
This is the tree [translation](translate-vmir.md) receives.

## Invariants

[View all invariants by boundary](invariants.md)

### Contract invariants

#### `RETRY-PROGRESS`

The [retry loop](../../src/pipeline.rs#L189) must identify a new rejection
after [disambiguation](../../src/pipeline.rs#L221), [typechecking](../../src/pipeline.rs#L245)
or [translation](../../src/pipeline.rs#L258) fails. Otherwise it stops.
[I/O](../../src/pipeline.rs#L161), parsing, [duplicate globals](../../src/pipeline.rs#L204),
[macro expansion](../../src/pipeline.rs#L229) and [analysis](../../src/pipeline.rs#L264)
can fail the whole file. For example, a cycle involving a predicate and a
function can prevent an unrelated method from reaching verification.

#### `UNIT-NAME-AGREEMENT`

[Rejection](../../src/pipeline.rs#L343) looks up errors by
[raw unit name](../../src/viper/units.rs#L150). The
[interned name](../../src/viper/units.rs#L168), [typechecker](../../src/viper/typecheck/mod.rs#L3375)
and [translator](../../src/translate/mod.rs#L194) must agree with that key.
An unmatched name cannot advance the retry. See the [constructor case](#open-questions).

#### `NO-LOCAL-SHADOWS-GLOBAL`

[`LocalEnv::declared`](../../src/viper/typecheck/mod.rs#L147) checks conflicts with
globals, labels, visible locals and retired names from enclosing scopes.
ADT fields are an exception. [`MethodNames::collect`](../../src/viper/typecheck/mod.rs#L2363)
checks duplicate labels and clashes with globals separately.

#### `LOCALS-UNIQUE-PER-METHOD`

Locals with the same name in disjoint blocks are renamed `x#2`, `x#3`, … so
every local in the typed AST is unique within its method.

- **Established** — `MethodNames::collect` in [`typecheck/mod.rs`](../../src/viper/typecheck/mod.rs#L2363).
- **Relied on** — translate's per-method name → value map ([`decl/method.rs`](../../src/translate/decl/method.rs#L248)).

#### `PURE-FORALL-TRIGGERS`

For a [pure source `forall`](../../src/viper/typecheck/mod.rs#L1827),
[`check_triggers`](../../src/viper/typecheck/mod.rs#L2972) requires explicit
groups covering the binders. The [instance machinery](instances.md) also
receives triggers from other sources.

- A [quantified permission](../../src/viper/typecheck/mod.rs#L2209) may omit
  triggers. [Spatial lowering](../../src/translate/spatial.rs#L381) can use
  the location as a trigger, or leave the group list empty.
- For a generic domain axiom, [translation](../../src/translate/decl/domain.rs#L269)
  infers triggers for type binders. [Failure](../../src/translate/decl/domain.rs#L196)
  is [unsupported](../../src/translate/errors.rs#L43).
- [Antecedent triggers](../../src/translate/pure_exp.rs#L1110) can change
  the groups during lowering. The [option](../../src/config.rs#L72) defaults to on.

### Internal invariants

#### `UNITS-BEFORE-INTERNING`

Units are computed once, on raw identifiers, before any pass runs. Every retry
round filters the *original* parsed AST.

- **Established** — [`pipeline.rs`](../../src/pipeline.rs#L169).

## Reading diagnostics

The [unsupported scan](../../src/pipeline.rs#L169) precedes macro expansion.
A method depending on a rejected macro can therefore appear as `SKIP` while
the macro is `UNSUPPORTED`. [Phase timings](../../src/pipeline.rs#L145)
describe only the last round. Names also change representation. The front
end’s interner and the [two VMIR interners](../../src/vmir/mod.rs#L49) for
member names and location groups have separate keys.

## Open questions

- [Name-based dependencies](../../src/viper/units.rs#L109) can skip a unit
  that merely mentions a rejected name. Would a more precise dependency
  graph save enough units to justify building it before typechecking?
- [Unit construction](../../src/viper/units.rs#L69) groups a constructor
  with its ADT. Later naming functions can use the constructor’s own name.
  Would an error attributed solely to a constructor stop the whole file?
  This case still needs a reproducer.

---

**Front end** · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
