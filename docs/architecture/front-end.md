<sub>[← Map](README.md) · **① Front end** · [② Translate + VMIR](translate-vmir.md) · [③ Driver](driver.md) · [④ Heap](heap.md) · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · [★ Index](invariants.md)</sub>

# ① Front end: parse, resolve, typecheck

Turns source text into a typed AST, one *unit* at a time. The front end is built
so that one bad declaration costs only that declaration and its dependents. Parse errors, duplicate globals, macro errors and
analysis errors fail the whole file. A retry that cannot identify a new unit
to reject also stops with a file error.

[All modules](modules.md) · [Front end](#front-end) · [Contracts](#contract-invariants) · [Diagrams](#how-it-works) · [Internal rules](#internal-invariants)

## Front end

Turn source into a typed program while isolating errors to the smallest set of units. The pipeline parses once and retries the passes and typechecking together.

| Boundary | What to know |
|---|---|
| **Interface** | [`vpr_program(text)`](../../src/viper/parser.rs#L376) returns a parsed tree or syntax error. After the passes, [`typecheck_program_reporting(tree, interner, globals)`](../../src/viper/typecheck/mod.rs#L3236) consumes the interner and returns a typed tree plus named errors. The pipeline retries without failed units. |
| **Owned state** | Original parsed tree, unit names and dependencies, rejection set, per-round interner and typing environments. |
| **Decisions** | When to restart from raw identifiers, how to rewrite names and how to infer types before constructing the typed tree. |
| **Contract** | Keep [unit names stable](#unit-name-agreement), [locals unique](#locals-unique-per-method) and [triggers explicit](#triggers-explicit). Respect the [file-fatal exceptions](#parse-only-fatal). |
| **Internal rules** | Compute [units before interning](#units-before-interning). Each retry removes a newly rejected unit or ends in a file error. |
| **Dependencies** | The parser uses `peg` and typechecking uses `rusttyc`. The [pipeline](../../src/pipeline.rs#L181) coordinates retries, including errors returned by [translation](translate-vmir.md). |
| **Helpers** | The unsupported scan flags individual units. CFG construction rejects irreducible loops. |

## How it works

[Retries](#the-reject-and-retry-loop) · [Two ASTs](#the-two-asts) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Gotchas](#gotchas) · [Open questions](#open-questions)

**Why retry from the original tree?** The passes change the parsed tree in
place. Once a declaration drops out, the remaining names must be resolved
again without it. Helium keeps the original input and filters it using unit
names computed before interning. That costs another pass through translation,
but an unrelated method can still reach the verifier.

Follow a rejection through [unit naming](#unit-name-agreement) and then
[dependency ordering](translate-vmir.md#scc-dependency-first). The first
determines what survives a retry. The second orders the survivors.

## The reject-and-retry loop

Driven by `run_file_timed` in [`pipeline.rs`](../../src/pipeline.rs#L130).

```mermaid
flowchart TD
    src[/".vpr text"/] --> parse["1 · Parse<br/>vpr_program"]
    parse -- "syntax error" --> fatal[/"whole file fails"/]
    parse --> units["2 · Units::of<br/>+ unsupported scan"]
    units --> filter["3 · Drop rejected units<br/>and their dependents"]
    filter --> intern["4 · Intern identifiers"]
    intern --> globals["5 · Collect globals"]
    globals -- "duplicate name" --> fatal
    globals --> disamb["6 · Disambiguate<br/>call kinds, e.f forms"]
    disamb --> macros["7 · Inline macros"]
    macros -- "macro error" --> fatal
    macros --> tc["8 · Typecheck<br/>constraints, then lowering"]
    tc --> tr["Translate (②)"]
    disamb -- "errors in units" --> reject{{"reject those units"}}
    tc -- "errors in units" --> reject
    tr -- "errors in units" --> reject
    reject --> filter
    tr --> done["AnalyzedProgram → verify"]
    classDef stop fill:#ffe4e6,stroke:#be123c,color:#4c0519
    class fatal,reject stop
    classDef out fill:#ccfbf1,stroke:#0f766e,color:#042f2e
    class done out
```

Each round re-runs steps 3 to 8 from the original parsed AST, without the
rejected units. A stage whose errors name no new unit becomes file-fatal, so the
loop always ends.

## Parts

| Step | Part | File | Role |
|---|---|---|---|
| 1 | Parser | [`viper/parser.rs`](../../src/viper/parser.rs) | `peg` grammar. Unimplemented syntax becomes an `Unsupported` node, not a parse error. |
| 2 | Units | [`viper/units.rs`](../../src/viper/units.rs) | Groups declarations into units and records what each provides and uses |
| 2 | Unsupported scan | [`viper/unsupported.rs`](../../src/viper/unsupported.rs) | Marks units using `exists`, `forperm`, wands, `epsilon`, imports, … |
| 4–7 | Passes | [`viper/parsed/passes/`](../../src/viper/parsed/passes) | Interning, disambiguation, macro expansion. All rewrite the parsed AST **in place**. |
| 5 | Globals | [`viper/globals.rs`](../../src/viper/globals.rs) | Global symbol table and Silver's duplicate-name rules |
| 8 | Typecheck | [`viper/typecheck/mod.rs`](../../src/viper/typecheck/mod.rs) | `rusttyc` inference, then lowering to the typed AST |
| — | Typed AST | [`viper/typed/ast.rs`](../../src/viper/typed/ast.rs) | A second, separate AST. Its types say what each context may contain (heap reads, `old`, `perm`). |
| — | CFG | [`viper/cfg.rs`](../../src/viper/cfg.rs), [`loops.rs`](../../src/viper/loops.rs) | Basic blocks from `if`/`while`/`goto`. Irreducible loops are rejected. |
| — | Driver | [`pipeline.rs`](../../src/pipeline.rs) | The loop above, and the result rows |

### The two ASTs

```mermaid
flowchart LR
    p[("parsed AST<br/>viper::Program")] -- "mutated in place by<br/>passes + typecheck" --> p
    p -- "typecheck lowers" --> t[("typed AST<br/>typed::Program")]
    t --> v["→ VMIR"]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class p,t state
```

The parsed AST is rewritten in place: identifiers are interned, macros deleted,
`Exp.ty` filled in. The typed AST is a fresh tree that owns the interner.

## Invariants

[View all invariants by category and status](invariants.md)

### Contract invariants

#### `PARSE-ONLY-FATAL`

After parsing, a failure rejects one unit and its dependents, never the file.
The exceptions are duplicate globals, macro errors and analysis errors.

- **Established** — module doc of [`pipeline.rs`](../../src/pipeline.rs#L5).
- **Exceptions** — [`pipeline.rs`](../../src/pipeline.rs#L204) (globals), [`#L229`](../../src/pipeline.rs#L229) (macros), [`#L264`](../../src/pipeline.rs#L264) (analyze).

#### `UNIT-NAME-AGREEMENT`

Every stage reports an error under the same unit name that `units::unit_name`
gives. A name the pipeline cannot match is **silently ignored**. If no new unit
was rejected, the error becomes file-fatal.

- **Established** — [`units::unit_name`](../../src/viper/units.rs#L150); the typecheck and translate `decl_name` functions.
- **Relied on** — `reject` in [`pipeline.rs`](../../src/pipeline.rs#L343).

#### `NO-LOCAL-SHADOWS-GLOBAL`

A local, binder or label may not reuse a global or label name. ADT field names
are the exception.

- **Established** — `LocalEnv::declared` / `add_local` in [`typecheck/mod.rs`](../../src/viper/typecheck/mod.rs#L147).
- **Relied on** — the name-based dependency over-approximation in `units.rs`, and translation's lookups by interned name.

#### `LOCALS-UNIQUE-PER-METHOD`

Locals with the same name in disjoint blocks are renamed `x#2`, `x#3`, … so
every local in the typed AST is unique within its method.

- **Established** — `MethodNames::collect` in [`typecheck/mod.rs`](../../src/viper/typecheck/mod.rs#L2378).
- **Relied on** — translate's per-method name → value map ([`decl/method.rs`](../../src/translate/decl/method.rs#L248)).

#### `TRIGGERS-EXPLICIT`

Every `forall` reaches VMIR with explicit, covering trigger groups. Triggers are
never inferred or dropped, because the verifier mints one instantiation rule per
group.

- **Established** — `check_triggers` in [`typecheck/mod.rs`](../../src/viper/typecheck/mod.rs#L2960).
- **Relied on** — [⑥ quantifier instantiation](rewrite-z3.md).

### Internal invariants

#### `UNITS-BEFORE-INTERNING`

Units are computed once, on raw identifiers, before any pass runs. Every retry
round filters the *original* parsed AST.

- **Established** — [`pipeline.rs`](../../src/pipeline.rs#L169).

## Shortcuts

None. The front end does no caching that could affect a verdict.

## Gotchas

- **Unsupported scan runs before macro expansion.** A method that uses a macro
  containing an unsupported construct is reported SKIP (it depends on the macro
  unit), not UNSUPPORTED.
- **Silent conversions.** `Perm` and `Rational` both become `Real`. `decreases`
  is accepted and dropped. `new(*)` expands to every declared field.
- **Three interners.** The front-end interner, the VMIR member-name interner and
  the location-group interner. Their keys are not interchangeable.
- **Retry cost.** Each retry round re-runs interning through translation from
  scratch. Phase timings record only the last round.

## Open questions

- **`dependents_of` is name-based** ([`units.rs`](../../src/viper/units.rs#L109)):
  any unit that *mentions* a rejected unit's name is skipped. This
  over-approximates and is safe, but it can SKIP more than needed.
