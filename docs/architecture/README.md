# Helium architecture map

A clickable map of how Helium turns a `.vpr` file into verdicts. Start here,
then open a part for its own diagram, the **invariants** it relies on, and the
**shortcuts** (caches, fast paths, probes) it takes.

> GitHub renders the diagrams but does not let you click inside them. Every
> diagram is followed by a table whose numbers match the boxes. Click there.

## The pipeline

```mermaid
flowchart TD
    vpr[/".vpr file"/] --> FE
    subgraph FE["① Front end · src/viper"]
        direction LR
        parse["Parse"] --> passes["Passes<br/>intern · disambiguate · macros"]
        passes --> resolve["Resolve globals"] --> tc["Typecheck"]
    end
    FE -- "typed::Program" --> TR
    subgraph TR["② Translate + VMIR · src/translate, src/vmir"]
        direction LR
        lower["Lower to VMIR"] --> analyze["Analyze<br/>dependency graph · SCC order"]
    end
    TR -- "AnalyzedProgram" --> VE
    subgraph VE["③ Verify driver · src/verify"]
        direction LR
        sched["Schedule units<br/>functions and resources first"] --> unit["Verify one unit<br/>method · function · resource"]
        unit -- "certificate" --> sched
    end
    VE --> CORE
    subgraph CORE["Per-unit engine"]
        direction LR
        heap["④ Symbolic heap<br/>produce · consume · join"] -- "obligations" --> prover["⑤ Prover ladder<br/>prove_under_pc"]
        prover --> egraph[("⑥ E-graph + rules<br/>Z3 last")]
    end
    VE --> out[/"OK · FAIL · SKIP · UNSUPPORTED"/]
```

| # | Part | What it owns | Page |
|---|------|--------------|------|
| ① | Front end | Parsing, name resolution, typechecking, per-unit rejection | [front-end.md](front-end.md) |
| ② | Translate + VMIR | Lowering to the block-structured SSA IR; dependency order | [translate-vmir.md](translate-vmir.md) |
| ③ | Verify driver | Unit scheduling, certificates, skipping dependents of failures | [driver.md](driver.md) |
| ④ | Symbolic heap | Chunks, permission amounts, produce/consume, joins, quantified permissions | [heap.md](heap.md) |
| ⑤ | Prover | `prove_under_pc`: the tier ladder, block scratch graphs, memoization | [prover.md](prover.md) |
| ⑥ | Rewriting + Z3 | Rule families, saturation, quantifier instantiation, the Z3 backend | [rewrite-z3.md](rewrite-z3.md) |
| ★ | All invariants | One index of every named invariant | [invariants.md](invariants.md) |

## The idea in one paragraph

Helium is a symbolic-execution verifier for Viper. Each *unit* (method,
function, predicate or contract resource) is walked once, in dependency order.
What is known about a unit lives in an **e-graph** (egg, forked in
`vendor/egg`): terms are e-nodes, facts are merges with the `true` class, and
rewrite rules saturate it. Permissions and heap values live in a **symbolic
heap** kept *outside* the e-graph, which issues proof obligations as it
produces and consumes. Every obligation is a question `pc ⇒ goal`, answered by
climbing a **ladder of tiers**, cheapest first, with Z3 as the last rung. A
verified function or resource is exported as an add-only **certificate**
(a recipe of terms), which later units rebuild instead of re-walking the body.

## Three ideas that cut across every part

1. **The answer "not proven" is always safe.** Every shortcut either gives a
   verdict that is already proven, or gives up and lets the next rung try. See
   [`PROVER-FALSE-CONSERVATIVE`](prover.md#prover-false-conservative).
2. **Path conditions are never facts.** A fact that holds on one path enters the
   shared graph only as `guards ⇒ fact`. See
   [`GUARDED-ASSUMPTIONS-ONLY`](prover.md#guarded-assumptions-only).
3. **Certificates carry terms, not e-classes.** What a unit exports is a recipe
   that callers rebuild, so nothing proven inside a body (including its own
   precondition) leaks out. See [`CERTS-ADD-ONLY`](driver.md#certs-add-only).

## How to read the pages

Each part page has the same sections:

- **Diagram**: what the part is made of and how data flows through it.
- **Parts**: the files, with links.
- **Invariants**: rules that hold across files and that soundness or
  termination relies on. Each has a name like `PC-IS-DELTA`, the place it is
  *established*, and the places that *rely on* it. A change that touches one
  of these places should say which invariant it keeps.
- **Shortcuts**: work the part skips. The column *Can change a verdict?* says
  whether turning the shortcut off could change an answer, or only the speed.
- **Open questions**: things found while writing the map that look wrong or
  undocumented. Each is a candidate issue, not a confirmed bug.

Diagram shapes:

```mermaid
flowchart LR
    a["Stage or step"] --> b[("State that persists")]
    c{{"Shortcut / cache"}} -.-> d["Optional or fallback path"]
```

## Keeping it true

Line links point at the code as of commit `f8553698`; files move, so a link
names the function too. When a PR

- adds a stage, tier, cache or shortcut: add it to the part's diagram and
  *Shortcuts* table;
- relies on a new cross-file rule: name it, add it to the part page and to
  [invariants.md](invariants.md);
- breaks or retires an invariant: say so in the PR description and update the
  page in the same PR.
