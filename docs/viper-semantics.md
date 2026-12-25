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

## Which ADTs are allowed

The values of an ADT are finite. Helium accepts an ADT if both rules hold.

**1. It has a finite value,** one that can be built in finitely many steps. A constructor can be used once there is a value for each of its fields. The types that are no ADT all have values, and so does a type parameter of the ADT itself. In a field of type `Box[W]`, the parameter of `Box` stands for `W`.

```viper
adt List[T] { Nil() Cons(head: T, tail: List[T]) }   // accepted: `Nil()`
adt Tree { Node(sons: List[Tree]) }                  // accepted: `Node(Nil())`
adt Box[T] { Mk(content: T) }                        // accepted
adt Stream { More(head: Int, tail: Stream) }         // refused: a `Stream` needs another one first
adt W { InBox(b: Box[W]) }                           // refused: a `Box[W]` needs a `W` first
```

**2. It needs only finitely many types.** Write down the types of its fields that are ADTs, then those of their fields, and so on, with the type parameters as they are. This must come to an end.

```viper
adt Swap[A, B] { End() Next(a: A, s: Swap[B, A]) }   // accepted: `Swap[B, A]`, then `Swap[A, B]` again
adt Fixed[T] { Stop() Go(f: Fixed[List[Int]]) }      // accepted: only `Fixed[List[Int]]`
adt P[T] { Z() N(p: P[P[T]]) }                       // refused: `P[P[T]]`, then `P[P[P[T]]]`, and so on
```

An ADT that is refused is reported as unsupported, and all that depends on it is skipped.

A field of another type does not count for the second rule, whatever is inside of it, so this one is accepted:

```viper
adt Q[T] { Z() N(qs: Seq[Q[Q[T]]]) }
```

But the axioms about sequences can bring in the larger types one by one. A method that uses `Q` and needs the solver for several proofs can get slow or run out of memory. The same holds for a field whose type is a domain.

Silicon and Carbon accept the refused ones, too: they describe an ADT by axioms, and these do not say that its values are finite. (`Q` ends Silicon with an internal error.) Viper itself rejects an ADT without a constructor, and so does Helium.

Tests: `adt_without_a_finite_value.vpr` and `adt_of_ever_larger_types.vpr` in `tests/cases/unsupported/`, `adt/no_constructor.vpr` in `tests/cases/failing/`, and `adt/finite_values_and_types.vpr` in `tests/cases/passing/`.
