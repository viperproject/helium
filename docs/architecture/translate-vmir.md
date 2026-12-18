[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · [Invariants](invariants.md)

# Translation and VMIR

VMIR makes heaps, values and permission amounts explicit. The order of
blocks tells the walker when it can join heaps. The order of declarations
tells the driver when it can use a definition.

## Translation

Lower the typed tree to explicit value, permission and heap operations.

| Boundary | What to know |
|---|---|
| **Interface** | [`translate_reporting(typed, config)`](../../src/translate/mod.rs#L55) returns a complete VMIR program or named translation errors. On failure the pipeline filters the input and retries. |
| **Owned state** | Reserved member slots, metadata, temporary allocation and the current guard stack. |
| **Decisions** | When to reserve and fill slots, where to cut loops and which total pure expressions can share a temporary. |
| **Contract** | Emit [pc deltas](#pc-is-delta) and [block-local permission temporaries](#perm-temps-block-local). Calls depend on contract resources. |
| **Internal rules** | [Fill each slot once](#slot-filled-once). The [guard stack](../../src/translate/sink.rs#L222) tracks where the ambient guards end. |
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

[Lowering](#lowering-phases) · [VMIR](#the-shape-of-vmir) · [Guards](#which-guards-apply-to-an-instruction) · [Parts](#parts) · [Invariants](#invariants) · [Shortcuts](#shortcuts) · [Loops](#how-a-loop-becomes-acyclic)

**There are two orders to keep separate.** Within a method, translation
cuts loops at their invariants and puts predecessors before successors.
The [walker](driver.md#one-unit) can therefore merge incoming heaps before it
executes a block. Across units, analysis groups mutually dependent functions
into strongly connected components (SCCs). The [scheduler](driver.md#scheduling)
can verify those groups before their callers.

The distinction matters at a method call. A caller consumes the precondition and
receives the postcondition. Both are resources in VMIR. The callee’s method
body can run later because [nothing depends on it](#methods-are-sinks).

## Lowering phases

[Translation](../../src/translate/mod.rs#L55) runs three passes over the
members. **Declare** reserves slots so a body can refer to a member before
its definition exists. **Meta** prepares contracts, address types and ADT
information. **Define** fills the slots with lowered bodies. The resulting
program goes to [analysis](#vmir-analysis).

## The shape of VMIR

```mermaid
flowchart TD
    program["Program"] --> method["Method"]
    program --> fn["Function or resource"]
    program --> other["Domain, axiom or ADT"]
    method --> block["Block • predecessors and cube"]
    block --> join["Join instructions<br/>full guards"]
    block --> body["Body instructions<br/>extra guards"]
    fn --> straight["Straight-line instructions"]
    join --> inst["Instruction • pc, operation and origin"]
    body --> inst
    straight --> inst
```

**Resources** include [predicates](../../src/translate/decl/predicate.rs#L67),
[method contracts](../../src/translate/decl/method.rs#L53) and the
[precondition of a heap-dependent function](../../src/translate/decl/function.rs#L56).
A heap-free function’s precondition and a function’s postcondition are
[functions](../../src/translate/decl/function.rs#L60). A method call becomes
an [exhale followed by an inhale](../../src/translate/decl/method.rs#L1280).

### How a loop becomes acyclic

[Method lowering](../../src/translate/decl/method.rs#L238) builds the CFG
and rejects irreducible loops. It lowers the [invariant inline](../../src/translate/decl/method.rs#L821).

1. At the [head](../../src/translate/decl/method.rs#L589), exhale the invariant
   from the incoming heap. Keep the remainder as the loop frame.
2. Havoc loop variables and inhale the invariant into an empty heap.
   These head operations run in the join phase under the full path condition.
3. [Back edges](../../src/translate/decl/method.rs#L705) exhale the invariant.
   [Exit edges](../../src/translate/decl/method.rs#L583) use `Union` to add
   the frame back. This differs from a [branch merge](heap.md#join-at-a-control-flow-merge)
   where the two heaps describe alternatives.

### Temporaries

VMIR distinguishes `Val::Temp` (pure values), `HeapVal::Temp`
(heaps) and `PermVal` (permission amounts). Parameters are `Temp(0..n)`.

### Which guards apply to an instruction?

For a block reached under `b`, a body instruction guarded by `c` stores
only `c` in `Inst.pc`. The walker restores `b` to obtain `b ∧ c`. A join
may itself compute the literal that controls the block. Its instructions
therefore have an empty ambient cube and carry their full guards.

[Lowering](../../src/translate/sink.rs#L222) and
[execution](../../src/verify/eval.rs#L729) must agree about this boundary.
Inside a [quantifier](../../src/verify/eval.rs#L707), the host condition
already includes the block cube. See also [two conventions at proof call sites](prover.md#open-questions).

## Parts

| Part | File | Role |
|---|---|---|
| Coordinator | [`translate/mod.rs`](../../src/translate/mod.rs) | Runs declare → meta → define |
| Builder | [`translate/builder.rs`](../../src/translate/builder.rs) | Single-use declaration slots (`DeclSlot<T>`) |
| Context | [`translate/context.rs`](../../src/translate/context.rs) | Read-only lookup tables for names, contracts, address types |
| Sink | [`translate/sink.rs`](../../src/translate/sink.rs) | Instruction buffer, SSA numbering, path-condition stack, value numbering |
| Methods | [`translate/decl/method.rs`](../../src/translate/decl/method.rs) | Blocks, joins, phis, loop cuts, heap `Merge`/`Union` |
| Reaching conditions | [`translate/reach.rs`](../../src/translate/reach.rs) | Block reaching conditions as a BDD |
| Expressions | [`pure_exp.rs`](../../src/translate/pure_exp.rs), [`spatial.rs`](../../src/translate/spatial.rs), [`resource.rs`](../../src/translate/resource.rs) | Pure expressions, `acc(..)` assertions, locations |
| Other members | [`translate/decl/`](../../src/translate/decl) | Functions, predicates, domains, ADTs, fields |
| IR | [`vmir/`](../../src/vmir) | [`inst.rs`](../../src/vmir/inst.rs), [`pure.rs`](../../src/vmir/pure.rs), [`heap.rs`](../../src/vmir/heap.rs), [`quant.rs`](../../src/vmir/quant.rs), [`method.rs`](../../src/vmir/method.rs), … |
| Analyze | [`vmir/analyze.rs`](../../src/vmir/analyze.rs) | Dependency graph, SCC order, permission-temp locality check |

## Invariants

[View all invariants by boundary](invariants.md)

### Contract invariants

#### `PC-IS-DELTA`

`Inst.pc` holds only the literals beyond the block's own cube. The effective path
condition of a body instruction is `block.cube ++ inst.pc`. A join-phase
instruction carries its full pc, because the ambient cube is empty during the
join.

- **Established** — `Sink::with_ambient_cube` / `guard` in [`sink.rs`](../../src/translate/sink.rs#L222) as documented in [`vmir/inst.rs`](../../src/vmir/inst.rs#L9).
- **Relied on** — `collect_pc_lits` in [`eval.rs`](../../src/verify/eval.rs#L741) and `begin_block` [in the prover](../../src/verify/context/prove.rs#L306). Duplicating the cube affects [scratch matching](../../src/verify/context/prove.rs#L902).

#### `BLOCKS-TOPOLOGICAL`

Method blocks are stored so that every predecessor has a smaller index. Back
edges are cut and contribute no predecessor. This lets positional temps
(`vals[n] == Temp(n)`) work across blocks.

- **Established** — [`decl/method.rs`](../../src/translate/decl/method.rs#L329) and `Cfg::topo_order` in [`cfg.rs`](../../src/viper/cfg.rs#L164).
- **Relied on** — `verify_method` in [`declaration.rs`](../../src/verify/declaration.rs#L2515). This is checked by a `debug_assert` only.

#### `PERM-TEMPS-BLOCK-LOCAL`

Value and heap temps may be read from any later block. Permission temps must be
defined earlier in the *same* block.

- **Established** — [`sink.rs`](../../src/translate/sink.rs#L41).
- **Checked** — `check_perm_locality` in [`analyze.rs`](../../src/vmir/analyze.rs#L125).

#### `SCC-DEPENDENCY-FIRST`

`scc_order` lists dependencies first. A cyclic SCC may contain only functions.
[Address-typed calls](../../src/vmir/analyze.rs#L311) and
[location trigger heads](../../src/vmir/analyze.rs#L285) do not introduce
dependencies. [Axioms](../../src/vmir/analyze.rs#L241) are outside the schedule.

- **Established** — [`analyze.rs`](../../src/vmir/analyze.rs#L86).
- **Relied on** — the driver's scheduling ([driver](driver.md)).

#### `METHODS-ARE-SINKS`

Nothing depends on a method body. A call depends only on the callee's
`requires` / `ensures` resources, so method recursion never forms a cycle.

- **Established** — [separate declaration slots](../../src/translate/decl/method.rs#L51) and [call lowering](../../src/translate/decl/method.rs#L1280).
- **Relied on** — the driver verifies every method group last ([`verify/mod.rs`](../../src/verify/mod.rs#L65)).

### Internal invariants

#### `SLOT-FILLED-ONCE`

On [successful translation](../../src/translate/mod.rs#L187), every reserved declaration slot is filled exactly once. The token is moved, and
`finalize` panics on an empty slot. Bodies refer to callees only by `MemberId`,
so the define phase may run in any order.

- **Established** — [`builder.rs`](../../src/translate/builder.rs#L9), `finalize` at [`#L138`](../../src/translate/builder.rs#L138).

## Shortcuts

[Value numbering](../../src/translate/sink.rs#L82) lets total pure
expressions reuse temporaries across a method. [Calls](../../src/translate/sink.rs#L418)
include the full path condition in the key, so the same call under
different guards gets separate temporaries. [Permission temporaries](../../src/translate/sink.rs#L290)
and [`emit_pure_at`](../../src/translate/sink.rs#L465) bypass this sharing.

## Reading the implementation

Some comments predate block-structured VMIR. For branch heaps follow
[`Merge` emission](../../src/translate/decl/method.rs#L510) and the
[walker](../../src/verify/declaration.rs#L2515). For recursion follow
[the cycle check](../../src/vmir/analyze.rs#L92), which accepts
function-only cycles and rejects mixed ones.

---

[Front end](front-end.md) · **VMIR** · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
