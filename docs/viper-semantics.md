# What Helium does where Viper's verifiers disagree

In a few places Silicon and Carbon, Viper's own verifiers, disagree about what a program means. This page says what Helium does there.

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
