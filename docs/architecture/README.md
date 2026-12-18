# Helium architecture map

Helium verifies Viper programs by symbolic execution. Follow a `.vpr` file
through the pipeline or [trace a single call](walkthrough.md) from VMIR to Z3.

**[Module interfaces](modules.md)** · [Boundary leaks](modules.md#where-the-boundaries-leak) · [Reading order](#reading-order) · [Change guide](#where-to-start-a-change) · [Glossary](#glossary) · [Invariant index](invariants.md)

## The pipeline

**Open a part from the table below.** GitHub renders the diagrams as images,
so the numbered links live outside them.

```mermaid
flowchart TD
    vpr[/".vpr file"/] --> FE["① Front end<br/>Parse → intern → globals<br/>Disambiguate → macros<br/>Typecheck"]
    FE -- "typed::Program" --> TR["② Translate + VMIR<br/>Lower to VMIR<br/>Order dependency groups"]
    TR -- "AnalyzedProgram" --> VE
    subgraph VE["③ Verify driver"]
        direction LR
        sched["Schedule units<br/>Functions and resources<br/>before methods"] --> unit["Verify one unit<br/>Method, function<br/>or resource"]
        unit -- "certificate" --> sched
    end
    VE --> CORE
    subgraph CORE["Per-unit engine"]
        direction LR
        heap["④ Symbolic heap<br/>Produce · consume · join"] -- "obligations" --> prover["⑤ Prover ladder<br/>prove_under_pc"]
        prover --> egraph["⑥ E-graph + rules<br/>Z3 last"]
    end
    VE --> out[/"OK · FAIL · SKIP · UNSUPPORTED"/]
    classDef result fill:#ccfbf1,stroke:#0f766e,color:#042f2e
    class out result
```

| Part | Responsibility | Source |
|---|---|---|
| [① Front end](front-end.md) | Parse, intern identifiers, resolve globals, disambiguate, expand macros, typecheck and reject individual units | `src/viper` |
| [② Translate + VMIR](translate-vmir.md) | Lower to block-structured SSA, analyze dependencies and order strongly connected components (SCCs) | `src/translate`, `src/vmir` |
| [③ Verify driver](driver.md) | Schedule units, export certificates and skip dependents of failed units | `src/verify` |
| [④ Symbolic heap](heap.md) | Track chunks and permission amounts, produce, consume, join and handle quantified permissions | `src/verify/heap` |
| [⑤ Prover](prover.md) | Try proof tiers in `prove_under_pc`, manage block scratch graphs and memoize results | `src/verify/context` |
| [⑥ Rewriting + Z3](rewrite-z3.md) | Run rule families, saturate the graph, instantiate quantifiers and query Z3 | `src/verify/rewrite` and Z3 backend |
| [★ All invariants](invariants.md) | Look up every named invariant by what it protects | All parts |

**Flowchart key** · Rectangles show steps and diamonds mark decisions.
Blue highlights stored state, amber highlights shortcuts and caches, rose
marks rejection or a stop, and teal marks results. Dashed arrows in the
[module diagram](modules.md#who-calls-whom) highlight dependencies that
cross the intended boundaries.

## Reading order

**[Walk through one field write, a branch and a call](walkthrough.md).**
See why the caller verifies first, what the call snapshot carries and which
of the 15 proof queries reaches Z3.

1. Start with [one unit](driver.md#one-unit). The driver is where the
   program representation, heap and prover meet. Notice which units
   export something a later unit can use.
2. Follow a branch from [the guards on an instruction](translate-vmir.md#which-guards-apply-to-an-instruction)
   to [the heap join](heap.md#join-at-a-control-flow-merge) and then
   [the guard on a saved proof](prover.md#cube-guarded-export).
   At each step, ask where the branch condition lives.
3. Follow a failed [permission check](heap.md#consume-cheapest-rung-first)
   down the [prover ladder](prover.md#the-prover-ladder). Check which
   [rules](rewrite-z3.md#where-the-rules-come-from) run before Z3 gets a turn.
4. Return to the [front end](front-end.md) for the boundary between a
   declaration that never reaches verification and a proof that fails.

## How verification works

Helium walks each *unit* (method, function, predicate or contract resource)
once in dependency order.

- **E-graph.** Helium uses egg (forked in `vendor/egg`) to track what it knows
  about a unit. Terms are e-nodes. Merging a term with the `true` class
  records a fact. Rewrite rules saturate the graph.
- **Symbolic heap.** The heap stores permissions and values outside the
  e-graph. Producing and consuming permissions generates proof obligations.
- **Prover.** Each obligation asks whether `pc ⇒ goal`. The prover tries
  the cheapest tier first and reaches Z3 last.
- **Certificates.** A verified function or resource exports an add-only
  recipe of terms. Later units rebuild it without walking the body again.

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

## Where to start a change

| If you want to change… | Start here | Then check |
|---|---|---|
| Syntax or error recovery | [Parsed and typed trees](front-end.md#the-two-asts) | [Unit names across retries](front-end.md#unit-name-agreement) |
| Branches or loops | [Block order](translate-vmir.md#blocks-topological) | [Instruction guards](translate-vmir.md#pc-is-delta) and [heap regions](heap.md#region-relative) |
| Calls or recursion | [What a caller gets](driver.md#what-a-caller-gets) | [When function facts become available](rewrite-z3.md#function-axioms-token-gated) |
| Permission arithmetic | [How consumption works](heap.md#consume-cheapest-rung-first) | [Conditional ownership](heap.md#presence-gates-amount) and [value agreement](heap.md#agree-before-take) |
| Proof caching | [Prover state](prover.md#what-the-prover-keeps-between-queries) | [ID lifetimes](prover.md#throwaway-ids-dont-leak) and [cache invalidation](prover.md#clean-invalidated-on-change) |
| Triggers or solver use | [Instantiation](rewrite-z3.md#quantifier-instantiation) and [Z3](rewrite-z3.md#z3-backend) | [Effort limits](prover.md#z3-and-the-effort-limit) and [instance guards](rewrite-z3.md#forall-instances-gated) |

## Glossary

### Between units

| Term | Meaning in Helium |
|---|---|
| [Unit](driver.md#one-unit) | One verification walk over a method, function or resource. Resources include predicates, contracts and loop invariants. |
| [`AxiomBase`](../../src/verify/context/mod.rs#L155) | Starting graph with program axioms already saturated, plus its rules, fresh counter and types. Each unit [clones it](../../src/verify/context/mod.rs#L243) before adding unit-specific rules. |
| [Certificate](driver.md#what-a-caller-gets) | A verified function or resource definition that later units can use. The maps are still called `fn_certs` and `certs`. |
| [Recipe](driver.md#certs-add-only) | Instructions for rebuilding terms with actual arguments in the caller’s graph. E-class IDs stay local to the original graph. |
| [Limited twin `f'`](driver.md#batch-no-self-unfold) | Uninterpreted version of a recursive function. Its lack of an unfold rule stops recursive expansion. |
| [`f%pre` token](rewrite-z3.md#function-axioms-token-gated) | Evidence at a particular call that permits the function definition and postcondition to be used for those arguments. |

### Inside a unit

| Term | Meaning in Helium |
|---|---|
| [Cube](../../src/verify/heap/cond.rs#L19) | A conjunction of literals. A heap literal pairs an e-class ID with a polarity. The empty cube means true. |
| [Ambient cube](translate-vmir.md#which-guards-apply-to-an-instruction) | Guards supplied by the surrounding phase. A block body supplies its block cube. A join supplies the empty cube. |
| [Path condition (pc) and delta](translate-vmir.md#pc-is-delta) | The full pc says when the instruction executes. `Inst.pc` stores only the extra guards beyond the ambient cube. |
| [Chunk](heap.md#data-model) | A location’s address and cell, including its permission amount and value, wrapped with a presence condition. |
| [Region](heap.md#region-relative) and [presence](heap.md#presence-gates-amount) | Region says where a heap was built. Presence says where a chunk exists within that region. Both must hold. |
| [Live or ground graph](prover.md#guarded-assumptions-only) | The unit’s persistent e-graph. A path-specific fact can live here as a guarded implication. |
| [Block scratch](prover.md#scratch-graph-lifecycle-methods-only) | A working copy of the live graph that assumes the current method block’s cube and mirrors live updates. |
| [Tier](prover.md#the-prover-ladder) and [`Effort`](prover.md#z3-and-the-effort-limit) | A tier is one attempt at proving a goal. Effort sets how far the prover may go if earlier attempts fail. |

## How to maintain the map

Each part starts with module interfaces, followed by diagrams. **Parts** links to the files.
**Invariants** names the rules that protect soundness, termination and
other properties. Each entry explains where a rule is established and what
relies on it. When changing either side, say which invariant you preserve.

**Shortcuts** lists the work each optimization saves. *Can change a verdict?*
distinguishes speed from changes in what Helium can prove. **Open questions**
records suspected problems and documentation gaps. Treat them as candidates
for investigation.

The original line links refer to `f8553698`. Keep function names alongside
links so readers can still find the code after it moves.

- When adding a stage, tier, cache or shortcut, update the diagram and
  *Shortcuts* table.
- Name new cross-file rules on the part page and add them to the
  [invariant index](invariants.md).
- When breaking or retiring an invariant, explain the change in the PR
  description and update the page in the same PR.
