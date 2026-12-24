# What Helium does where Viper's verifiers disagree

In a few places Silicon and Carbon, Viper's own verifiers, disagree about what a program means. This page says what Helium does there, and where all three accept something surprising.

## `perm` inside `unfolding`

`perm` counts what is held right now. Opening a predicate to look into it does not change that:

```viper
field f: Int

predicate P(x: Ref) { acc(x.f) }

method opened(x: Ref)
  requires P(x)
{
  assert unfolding P(x) in perm(x.f) == write   // fails: `perm(x.f)` is `none`
}
```

Silicon accepts this: it counts what is inside of the opened predicate, until the same `exhale` has given something away. Carbon rejects it, but some of its checks, such as preconditions, count the opened predicate.

Tests: `perm_inside_an_unfolding.vpr` in `tests/cases/passing/` and `tests/cases/failing/`.

## `perm` in the condition of a loop

It counts what the loop holds, which is what the invariant gives. After the loop the condition is known to be false for that same amount, although the method can hold more there:

```viper
field f: Int

method body_or_rest(x: Ref)
  requires acc(x.f)
{
  while (perm(x.f) == write)   // false: the loop holds nothing
    invariant true
  {
    assert false
  }
  assert false                 // fails
}
```

An `if` that decides whether to leave or to repeat a loop is treated alike: a `perm` in it counts what the loop holds at that `if`. Silicon, and in some programs Carbon, uses one amount for the body and another for the code after the loop. Both accept this program, since for them neither assertion is reached.

Tests: `loops/perm_in_condition.vpr` in `tests/cases/passing/` and `tests/cases/failing/`.

## `@opaque()` functions in axioms

A call of an `@opaque()` function shows the body only if it is written with `@reveal()`, also in an axiom:

```viper
@opaque()
function step(x: Int): Int { x + 1 }

domain D {
  function d(): Int
  axiom { d() == step(3) }
}

method m()
{
  assert d() == 4   // fails: nothing says what `step(3)` is
}
```

Silicon accepts this: it shows the body at every call in an axiom. Carbon rejects it.

Tests: `functions/opaque_in_an_axiom.vpr` in `tests/cases/passing/` and `tests/cases/failing/`.

## How much a `wildcard` is

A `wildcard` is one unknown amount above zero, picked anew each time the statement or contract is reached. In a quantified permission it is the same amount for all locations. In front of a predicate it is one factor: the same part is given or taken of everything in the body.

```viper
field f: Int

method same(s: Set[Ref], a: Ref, b: Ref)
  requires a in s && b in s
{
  inhale forall x: Ref :: { x in s } x in s ==> acc(x.f, wildcard)
  assert perm(a.f) == perm(b.f)   // verifies
}
```

Silicon does the same. Carbon does so where permission is given away, but where it is received each location has an amount of its own, so it rejects this program.

**That the amount is small enough is assumed.** Where a `wildcard` is given away, Helium checks that every location holds something, and assumes that one amount is small enough for all of them. For finitely many locations there always is one. For infinitely many there may be none, and then Helium can prove `false`, as Silicon and Carbon can:

```viper
predicate Q(p: Perm)

method by_exhale()
  requires forall p: Perm :: { Q(p) } none < p ==> acc(Q(p), p)      // each `Q(p)` is held with `p`
{
  exhale forall p: Perm :: { Q(p) } none < p ==> acc(Q(p), wildcard) // no amount above zero is below every `p`
  var k: Perm := write - perm(Q(write))                              // the amount that was taken
  assert perm(Q(k / 2)) < none                                       // `Q(k / 2)` had `k / 2`, and `k` was taken
  assert false                                                       // verifies
}
```

To be safe with infinitely many locations, write an amount in place of the `wildcard`. It is checked at every location.

**It can be less than what is held in total.** Helium and Silicon keep permission in the pieces in which it was received, and a `wildcard` is below what one piece has. If no piece is known to be enough by itself, Helium may take it from several together. Carbon only takes it below all that is held at the location. For example, let `x.f` and `y.f` be held with a half each, and let nothing say whether `x == y`. Then `exhale acc(x.f, wildcard) && acc(y.f, 1/2)` verifies in Helium and Silicon and fails in Carbon. Carbon's may be the better rule, since it does not depend on how the permission was received.

Tests: `qp/wildcard_is_one_amount.vpr` in `tests/cases/passing/` and `tests/cases/failing/`, `qp/wildcard_assumes_one_amount.vpr` in `tests/cases/passing/` for the assumption, and `permissions/wildcard_is_below_one_piece.vpr` there for the last example.

## Recursive functions in an axiom

An axiom is trusted, also in that the calls in it end. If one does not, `false` can follow in members that never call the function:

```viper
domain D {
  function g(n: Int): Int
  axiom { forall n: Int :: { g(n) } g(n) == up(n) }
}
function up(n: Int): Int { up(n) + 1 }

method m() {
  var y: Int := g(0)
  assert false        // verifies
}
```

Silicon and Carbon accept this, too. They reject `up` only if it has a clause such as `decreases n`, which Helium does not check. So Helium warns:

```text
[WARNING] an axiom needs recursive functions without a termination measure; if a call of one does not end, the axiom can prove `false` (members: 1, `--json` names them)
```

It names every recursive function that an axiom calls, itself or through the bodies and postconditions of other functions, if the function does not claim that it ends for all arguments: it has no `decreases` clause, or only ones with a condition (`decreases n if n > 0`) or a `*`.

Test: `tests/cases/warnings/recursion_in_an_axiom.vpr`.
