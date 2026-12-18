[Map](README.md) · **Worked example** · [Boundaries](modules.md) · [Invariants](invariants.md)

# One field, two branches and a call

The important value in this example is the one that `old(x.f)` denotes.
On the branch where `client` writes the field, `inc` must add one to **five**,
even though the field was zero when `client` started.

```viper
field f: Int

method inc(x: Ref)
  requires acc(x.f)
  ensures acc(x.f) && x.f == old(x.f) + 1
{
  x.f := x.f + 1
}

method client(y: Ref)
  requires acc(y.f) && y.f >= 0
  ensures acc(y.f) && y.f > 0
{
  if (y.f == 0) {
    y.f := 5
  }
  inc(y)
}
```

## Two snapshots

Call the entry value of `y.f` **v**, the value just before the call **u**,
and the value after the call **w**. Both methods require full permission.
The caller can use the callee’s contract as long as it transfers that share.

```mermaid
flowchart TD
    entry["Enter client • full share, v ≥ 0"] --> test{"v = 0?"}
    test -- "yes" --> put["Write 5"]
    test -- "no" --> keep["Keep v"]
    put --> join["Join • full share, u = ite(v = 0, 5, v)"]
    keep --> join
    join --> give["Exhale inc requires • capture u"]
    give --> take["Inhale inc ensures • full share, w = u + 1"]
    take --> check["Exhale client ensures • return share and prove w > 0"]
    classDef snapshot fill:#dbeafe,stroke:#2563eb,color:#172554
    class entry,give snapshot
```

The first snapshot belongs to `client#requires`. The second belongs to
`inc#requires` and supplies the old state for `inc#ensures`. Substituting
the first snapshot for the second would yield `w = 1` on the write path.
The contract actually yields `w = 6` there.

## Why the caller can run first

The important ordering constraint is [resources before methods](driver.md#functions-before-methods).
A [resource walk](../../src/verify/declaration.rs#L2616) produces a reusable
definition. The separate method walk proves that the body satisfies the contract.

## Translation makes the transfer explicit

Here is the shape of `client` in the printed VMIR, with spacing condensed.
`e` names a value, `h` a heap. Angle brackets give the block’s cube.
`e1` captures the state at method entry. `e5` captures the state at the
call, **after** the conditional write.

```text
bb0 <>:
  join:
    e0: Ref := fresh
    e1: client#requires@snap := fresh
    h0 := empty inhale client#requires(e0) @ 1/1 with e1
  body:
    e2: &[f] Int @ 1/1 := f(e0)
    e3: Int := *[h0] e2
    e4: Bool := e3 == 0
bb1 <e4> from bb0:
  body: h1 := h0 assign e2 5
bb2 <!e4> from bb0:
  body:
bb3 <> join e4 [bb1, bb2]:
  join: h2 := merge e4 ? h1 : h0
  body:
    h3, e5 := h2 exhale inc#requires(e0) @ 1/1
    h4 := h3 inhale inc#ensures(e0, e5) @ 1/1 with fresh
    h5 := h4 exhale client#ensures(e0, e1) @ 1/1
```

Compare [method entry](../../src/translate/decl/method.rs#L272),
[call exhale](../../src/translate/decl/method.rs#L1280),
[call inhale](../../src/translate/decl/method.rs#L1303) and
[method exit](../../src/translate/decl/method.rs#L680). The call uses both
contract resources. No instruction enters the callee’s body.

## What remains to prove

At the join, each arm owns the whole field. The [heap](heap.md#join-at-a-control-flow-merge)
selects between the two *values*. Adding the permissions would count the
same share twice. Exhaling `inc#requires` transfers that share and leaves
the caller with no access to the field. Inhaling `inc#ensures` restores
access with a new symbolic value `w` and relates it to the saved `u`.

The arithmetic obligation at the exit of `client` is equivalent to

```text
v ≥ 0  ∧  u = ite(v = 0, 5, v)  ∧  w = u + 1   ⇒   w > 0
```

On the write path the answer is six. On the other path `v ≥ 0` suffices
to show `v + 1 > 0`. This argument explains the goal independently of which
[proof step](prover.md) succeeds. Checking `inc` itself is a separate
obligation. Its assignment must establish the very relation the caller used.

## What the verifier did

On `90b0a7de` all six units passed. The four contract resources ran first
(`client#requires`, `client#ensures`, `inc#requires`, `inc#ensures`), then
`client` and finally `inc`. The [walker](../../src/verify/declaration.rs#L1377)
assumes the contract Boolean under a positive scale on inhale and checks
it on exhale. All the scales here are one.

| Proof calls | Result in this run |
|---|---|
| 12 permission amount checks | The goal was already true. |
| 2 contract Booleans, `inc#requires` at the call and `inc#ensures` at the return | Both were already true. No live saturation was needed to prove the equality in `inc`. |
| 1 contract Boolean, `client#ensures` | In `bb3`, Z3 found the negation of `0 < w` inconsistent with the facts. |

There are two routes to a true reflexive equality, the
[constructor](../../src/verify/egraph/host.rs#L710) and the
[identity rule](../../src/verify/rewrite/structural.rs#L290).
The counters tell us when the proof succeeded, without distinguishing
which route established the equality.

<details>
<summary>Reproduce the VMIR, aggregate counters and solver query</summary>

Save the Viper block as `tiny.vpr` and run from the repository root.

```sh
cargo build --bin translate --bin verify
./target/debug/translate tiny.vpr
./target/debug/verify tiny.vpr --breakdown
HELIUM_Z3_LOG=z3.jsonl ./target/debug/verify tiny.vpr
```

The plain translator prints the VMIR. On this revision `--derived` also
reaches a [display panic](../../src/vmir/display.rs#L107).
The rerun confirmed 14 immediate successes and one solver call. The
breakdown of those 14 calls by obligation comes from logging individual
calls in a temporary copy of `456d46c2`. The solver log identifies
`method_post/resource_bool` on the final exhale, with no path literals.
The branch decision is already inside `u`.

</details>

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
