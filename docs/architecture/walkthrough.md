[← Architecture map](README.md) · [Module interfaces](modules.md) · [Prover tiers](prover.md#the-prover-ladder)

# One field, two branches and a call

How can Helium verify `client` before it verifies `inc`? Follow the
permission to `y.f`. The caller gives it up, gets it back with a fresh
value, then proves that value positive. The caller learns how the new value relates to the old one from the
callee’s contract.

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

## The driver checks the contracts first

At `41d65f22`, all six units passed. These were the result rows in order.

| Order | Units | What the walk establishes |
|---|---|---|
| 1–2 | `client#requires`, `client#ensures` | The caller’s contract resources are well formed. |
| 3–4 | `inc#requires`, `inc#ensures` | The callee’s contract resources are well formed. |
| 5 | `client` | Assuming the contract of `inc`, the caller meets its own contract. |
| 6 | `inc` | The implementation meets the contract used above. |

The important ordering constraint is [resources before methods](driver.md#functions-before-methods).
A [resource walk](../../src/verify/declaration.rs#L2678) produces a reusable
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

## The heap hands off the value

Write `v` for the value of `y.f` in the entry snapshot and `w` for the fresh
value received from `inc`. This table abbreviates the observed symbolic terms.

| Step | Permission and value after the step | What the verifier learns or checks |
|---|---|---|
| Inhale `client#requires` → `h0` | Full, `v` | Assume `v ≥ 0`. The read uses the sole chunk. |
| True arm → `h1` | Full, `5` under `v == 0` | The write changes the value on this arm. |
| False arm | Still `h0` | There is no write. |
| Join → `h2` | Full, `u = ite(v == 0, 5, v)` | Both arms own the field. Only the value needs a choice. |
| Exhale `inc#requires` → `h3` | Empty | Transfer the full share. Snapshot `e5` carries `u`. |
| Inhale `inc#ensures` → `h4` | Full, `w` | Assume `w == u + 1`. The callee’s `old(x.f)` refers to `u`. |
| Exhale `client#ensures` → `h5` | Empty | Return the share and prove `0 < w`. |

The [walker](../../src/verify/declaration.rs#L1413) assumes the resource
Boolean on inhale under a positive scale and checks it on exhale. Here every
scale is one. The [literal permission checks](../../src/verify/heap/algebra/perm.rs#L452)
and [sole-chunk read](../../src/verify/heap/view.rs#L160) explain why there
is no separate prover query for every access.

## Only one query reaches Z3

The verifier made 15 proof calls across all six units.

| Calls | Successful tier | Goal |
|---|---|---|
| 13 | 3 · `goal_true` | Permission amount checks and the trivial Boolean of `inc#requires` |
| 1 | 6 · live saturation | In `inc`, the postcondition compares the computed sum to itself. `eq-refl` fires. |
| 1 | 8 · Z3 | In `client`, the final `0 < w` remains open after scratch processing and `ite_decompose`. Z3 reports `unsat` for the negated goal. |

To see why the last proof works, substitute `u` into `w == u + 1`.
When `v == 0`, the result is six. Otherwise `v ≥ 0` implies `v + 1 > 0`.
That is a human explanation of the result. The [prover](prover.md#the-prover-ladder)
does not split the goal into those cases.

<details>
<summary>How the trace was collected</summary>

The input above was saved as `tiny.vpr` outside the repository. The run used
`cargo run -q --bin translate -- <path>/tiny.vpr --derived` and the debug
`verify` binary with `--breakdown`, `--json` and `HELIUM_Z3_LOG` in separate
runs. On this revision `--derived` printed the VMIR before failing in
[the display code](../../src/vmir/display.rs#L107). The verification run
completed successfully.

Additional logging in a temporary copy associated the heap states and
individual proof calls with instructions. Its counters matched the original
run. The observed tier counts describe this example and revision.

</details>
