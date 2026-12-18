<sub>[← Map](README.md) · [① Front end](front-end.md) · **② Translate + VMIR** · [③ Driver](driver.md) · [④ Heap](heap.md) · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · [★ Index](invariants.md)</sub>

# ② Translate and VMIR

Lowers the typed AST to **VMIR**, a block-structured SSA IR in which heaps,
values and permissions are explicit temporaries. Then it computes the order in
which units must be verified.

[All modules](modules.md) · [Translation](#translation) · [VMIR analysis](#vmir-analysis) · [Contracts](#contract-invariants) · [Diagrams](#how-it-works) · [Internal rules](#internal-invariants)

## Translation

Lower the typed tree to explicit value, permission and heap operations.

| Boundary | What to know |
|---|---|
| **Interface** | [`translate_reporting(typed, config)`](../../src/translate/mod.rs#L55) returns a complete VMIR program or named translation errors. On failure the pipeline filters the input and retries. |
| **Owned state** | Reserved member slots, metadata, temporary allocation and the current guard stack. |
| **Decisions** | When to reserve and fill slots, where to cut loops and which total pure expressions can share a temporary. |
| **Contract** | Emit [pc deltas](#pc-is-delta) and [block-local permission temporaries](#perm-temps-block-local). Calls depend on contract resources. |
| **Internal rules** | [Fill each slot once](#slot-filled-once). The [guard stack](../../src/translate/sink.rs#L212) tracks where the ambient guards end. |
| **Dependencies** | [Typed tree](front-end.md), VMIR declarations and instructions, and [trigger configuration](../../src/translate/mod.rs#L61). The pipeline runs [VMIR analysis](#vmir-analysis) next. |
| **Helpers** | The builder manages slots. The sink emits guarded instructions. Expression lowering emits operations into the sink. |

## VMIR analysis

Give the driver an execution order over declarations and a common representation for walking their bodies.

| Boundary | What to know |
|---|---|
| **Interface** | [`analyze(program)`](../../src/vmir/analyze.rs#L82) consumes VMIR and returns [`AnalyzedProgram`](../../src/vmir/analyze.rs#L27) or an analysis error. In this graph an edge points from a dependency to its dependent. |
| **Owned state** | Program declarations, blocks and instruction lists, dependency graph and ordered groups. |
| **Decisions** | How to compute dependency groups and check permission temporary locality. |
| **Contract** | Return [dependencies first](#scc-dependency-first). [Methods are sinks](#methods-are-sinks). The walker expects [topological block order](#blocks-topological), checked only in debug builds. |
| **Internal rules** | Reject non-function cycles during analysis. Check permission uses against definitions in the same block. |
| **Dependencies** | Analysis uses only the VMIR representation here. [Translation](#translation) builds that representation and the [driver](driver.md) consumes the result. |
| **Helpers** | The instruction representation distinguishes join and body guards. The locality check validates permission temporaries. |

## How it works

[Lowering](#lowering-phases) · [VMIR](#the-shape-of-vmir) · [Guards](#which-guards-apply-to-an-instruction) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Open questions](#open-questions)

**There are two orders to keep separate.** Within a method, translation
cuts loops at their invariants and puts predecessors before successors.
The [walker](driver.md#one-unit) can therefore merge incoming heaps before it
executes a block. Across units, analysis groups mutually dependent functions
into strongly connected components (SCCs). The [scheduler](driver.md#scheduling)
can verify those groups before their callers.

The distinction matters at a call. A caller consumes the precondition and
receives the postcondition. Both are resources in VMIR. The callee’s method
body can run later because [nothing depends on it](#methods-are-sinks).

## Lowering phases

```mermaid
flowchart TD
    typed[("typed::Program")] --> declare["1 · Declare<br/>reserve one slot per member"]
    declare --> meta["2 · Meta<br/>contracts, address types,<br/>ADT info"]
    meta --> define["3 · Define<br/>fill each slot"]
    define --> prog[("vmir::Program")]
    prog --> analyze["4 · Analyze<br/>dep graph, SCCs,<br/>perm-temp locality"]
    analyze --> ap[("AnalyzedProgram<br/>program + dep_graph + scc_order")]
    classDef state fill:#dbeafe,stroke:#2563eb,color:#172554
    class typed,prog,ap state
```

## The shape of VMIR

```mermaid
classDiagram
    class Program {
        decls: TiVec~MemberId, Declaration~
        interner
        groups
    }
    class Declaration {
        <<enum>>
        Domain
        Axiom
        Function
        Method
        Resource
        Adt
    }
    class Method {
        blocks: in topological order
        entry
    }
    class Block {
        cube: path literals
        preds: Entry | From | Join
        join: Vec~Inst~
        body: Vec~Inst~
        h_out
    }
    class Inst {
        pc: delta over the block cube
        heap
        kind: Pure/Heap/Perm/Assume/Assert/Refute
        origin
    }
    class Resource {
        params
        precond: SelfFramed | Ctx
        body: insts, then result heap and value
    }
    class Function {
        params
        requires
        body: straight-line insts
    }
    Program --> Declaration
    Declaration --> Method
    Declaration --> Function
    Declaration --> Resource
    Method --> Block
    Block --> Inst
    Function --> Inst
    Resource --> Inst
```

**Resources** cover predicates, `m#requires` / `m#ensures`, the precondition
of a heap-dependent function, and loop invariants. A method call is lowered to an
`Exhale` of the callee's precondition resource and an `Inhale` of its
postcondition resource. A loop is cut: exhale the invariant on entry, havoc and
inhale at the head, exhale at the back edge. **The verifier never sees a cycle.**

There are three value namespaces: `Val::Temp` (pure values), `HeapVal::Temp`
(heaps) and `PermVal` (permission amounts). Parameters are `Temp(0..n)`.

### Which guards apply to an instruction?

For a block reached under `b`, a body instruction guarded by `c` stores
only `c` in `Inst.pc`. The walker restores `b` to obtain `b ∧ c`. A join
may itself compute the literal that controls the block. Its instructions
therefore have an empty ambient cube and carry their full guards.

[Lowering](../../src/translate/sink.rs#L212) and
[execution](../../src/verify/eval.rs#L728) must agree about this boundary.
Inside a [quantifier](../../src/verify/eval.rs#L706), the host condition
already includes the block cube. Adding it again can disable scratch reuse
even though the repeated literal makes no logical difference.

## Parts

| Part | File | Role |
|---|---|---|
| Coordinator | [`translate/mod.rs`](../../src/translate/mod.rs) | Runs declare → meta → define |
| Builder | [`translate/builder.rs`](../../src/translate/builder.rs) | `DeclSlot<T>`: each slot can be filled only once, and must be filled |
| Context | [`translate/context.rs`](../../src/translate/context.rs) | Read-only lookup tables: names, contracts, address types |
| Sink | [`translate/sink.rs`](../../src/translate/sink.rs) | Instruction buffer, SSA numbering, path-condition stack, value numbering |
| Methods | [`translate/decl/method.rs`](../../src/translate/decl/method.rs) | Blocks, joins, phis, loop cuts, heap `Merge`/`Union` |
| Reaching conditions | [`translate/reach.rs`](../../src/translate/reach.rs) | Block reaching conditions as a BDD |
| Expressions | [`pure_exp.rs`](../../src/translate/pure_exp.rs), [`spatial.rs`](../../src/translate/spatial.rs), [`resource.rs`](../../src/translate/resource.rs) | Pure expressions, `acc(..)` assertions, locations |
| Other members | [`translate/decl/`](../../src/translate/decl) | Functions, predicates, domains, ADTs, fields |
| IR | [`vmir/`](../../src/vmir) | [`inst.rs`](../../src/vmir/inst.rs), [`pure.rs`](../../src/vmir/pure.rs), [`heap.rs`](../../src/vmir/heap.rs), [`quant.rs`](../../src/vmir/quant.rs), [`method.rs`](../../src/vmir/method.rs), … |
| Analyze | [`vmir/analyze.rs`](../../src/vmir/analyze.rs) | Dependency graph, SCC order, permission-temp locality check |

## Invariants

[View all invariants by category and status](invariants.md)

### Contract invariants

#### `PC-IS-DELTA`

`Inst.pc` holds only the literals beyond the block's own cube. The effective path
condition of a body instruction is `block.cube ++ inst.pc`. A join-phase
instruction carries its full pc, because the ambient cube is empty during the
join.

- **Established** — `Sink::with_ambient_cube` / `guard` in [`sink.rs`](../../src/translate/sink.rs#L222); documented in [`vmir/inst.rs`](../../src/vmir/inst.rs#L9).
- **Relied on** — `collect_pc_lits` in [`eval.rs`](../../src/verify/eval.rs#L740) and `begin_block` ([⑤](prover.md)). Prepending the cube twice "would break `cube_matches`".

#### `BLOCKS-TOPOLOGICAL`

Method blocks are stored so that every predecessor has a smaller index. Back
edges are cut and contribute no predecessor. This lets positional temps
(`vals[n] == Temp(n)`) work across blocks.

- **Established** — [`decl/method.rs`](../../src/translate/decl/method.rs#L329); `Cfg::topo_order` in [`cfg.rs`](../../src/viper/cfg.rs#L164).
- **Relied on** — `verify_method` in [`declaration.rs`](../../src/verify/declaration.rs#L2583). This is checked by a `debug_assert` only.

#### `PERM-TEMPS-BLOCK-LOCAL`

Value and heap temps may be read from any later block. Permission temps must be
defined earlier in the *same* block.

- **Established** — [`sink.rs`](../../src/translate/sink.rs#L66).
- **Checked** — `check_perm_locality` in [`analyze.rs`](../../src/vmir/analyze.rs#L125).

#### `SCC-DEPENDENCY-FIRST`

`scc_order` lists dependencies first. A cyclic SCC may contain only functions. A
recursive predicate forms no cycle, because address-typed calls are not
dependencies.

- **Established** — [`analyze.rs`](../../src/vmir/analyze.rs#L86).
- **Relied on** — the driver's scheduling ([③](driver.md)).

#### `METHODS-ARE-SINKS`

Nothing depends on a method body. A call depends only on the callee's
`requires` / `ensures` resources, so method recursion never forms a cycle.

- **Established** — [`decl/method.rs`](../../src/translate/decl/method.rs#L51).
- **Relied on** — the driver verifies every method group last ([`verify/mod.rs`](../../src/verify/mod.rs#L66)).

### Internal invariants

#### `SLOT-FILLED-ONCE`

Every reserved declaration slot is filled exactly once. The token is moved, and
`finalize` panics on an empty slot. Bodies refer to callees only by `MemberId`,
so the define phase may run in any order.

- **Established** — [`builder.rs`](../../src/translate/builder.rs#L9), `finalize` at [`#L138`](../../src/translate/builder.rs#L138).

## Shortcuts

Repeated total expressions can share a temporary across the method.
The restriction to total expressions matters when two uses run under
different guards.

| Shortcut | Where | What it skips | Can change a verdict? |
|---|---|---|---|
| Value numbering of total pure insts | [`sink.rs`](../../src/translate/sink.rs#L345) | Duplicate instructions across the method | No (same terms) |

## Open questions

- **Stale comments that contradict the code:**
  - [`viper/cfg.rs`](../../src/viper/cfg.rs#L4) says "VMIR is always emitted flat".
  - [`vmir/heap.rs`](../../src/vmir/heap.rs#L214) says `Merge` is "not emitted yet", but it is emitted in `decl/method.rs`.
  - `vmir/method.rs` and `decl/method.rs` say "heap is not phi'd".
  - [`analyze.rs`](../../src/vmir/analyze.rs#L263) says recursion is rejected.
