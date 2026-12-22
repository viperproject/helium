# marco_benchmark known limitations

Minimal programs, one per root cause, for the files of the
`marco_benchmark-importResolved` suite (`../HeliumBenchmarkData`) that Helium
does not verify. The file list is the union of two exports from the benchmark
database, `marco_benchmark_inconclusive.csv` (765 files, Helium crashed or
reported an unsupported construct) and `marco_benchmark_incomplete.csv` (252
files, Helium reported a failed check). The export names 1052 files; 35 Ru1
Prusti names in it match no file in the suite and are left out.

Measured on `main` at 4dfd65a6 with `verify --json`, 8 files at a time, 180 s
per file:

| | Files | Verify | Fail | Timeout |
|---|---|---|---|---|
| inconclusive | 765 | 0 | 745 | 20 |
| incomplete | 252 | 82 | 129 | 41 |
| **total** | **1017** | **82** | **874** | **61** |

The 82 files that now verify were fixed after the export was taken.

Each program fails in Helium with the error named in its header, and the
program is valid Viper that should verify. When one starts verifying,
the suite fails: move it to `tests/cases/passing/`.
Silicon was not run on the new cases. They follow Viper semantics: chained
comparisons, `Int * Perm`, macros that take a field name and macro-bound
variables are part of Viper.

## Ranked by how many files they block

**Blocked** counts files that report the error at least once. **Sole** counts
files where it is the only error, so fixing it alone makes them verify.
**Cumulative** counts files that verify after fixing that row and every row
above it. A `SKIP` (a member that depends on a rejected one) is not counted as
an error. Fixing one cause can reveal a failure it hid, so treat the counts as
upper bounds.

| Case | Error | Blocked | Sole | Cumulative | Main sources |
|---|---|---|---|---|---|
| *(fixed unless a binder occurs only in arithmetic or comparisons: `passing/quantifiers/axiom_without_trigger.vpr`, `unsupported/no_inferable_trigger.vpr`)* | a quantifier needs an explicit trigger | 261 | 95 | 95 | Nagini, Mendel, `Vi/viper`, `DaV/viper` |
| `inhale_exhale_expression.vpr` | inhale-exhale expression `[A, B]` (supported since; see below) | 178 | 38 | 218 | Nagini, Ru1 Prusti, Voila |
| *(no case: timeouts)* | over 180 s | 61 | 61 | 279 | Ru2 Prusti (30), Nagini (28), Gobra Dafny-book chap05 / chap10 |
| *(no case: see below)* | cannot find callable | 40 | 14 | 294 | reachability and flow preambles |
| *(fixed: `passing/qp/trigger_field_read_binder_free.vpr`)* | a trigger may only contain variables, literals and nested applications | 37 | 4 | 299 | Flow framework, Voila, Ru1 Prusti |
| *(no case: see below)* | unsupported construct: `exists` (supported since) | 31 | 1 | 311 | Voila, reachability, Nagini, Mendel |
| *(no case: Ru2 lifetime tokens)* | insufficient permission | 27 | 27 | 338 | Ru2 Prusti |
| *(no case: see below)* | assertion failed | 26 | 6 | 362 | Nagini, Ru2 Prusti, single files |
| `magic_wand.vpr` | magic wand `--*`, `package`, `apply` | 23 | 16 | 384 | Ru1 / Ru2 Prusti pledges |
| `macro_bound_variable_clash.vpr` | name already declared in this scope | 19 | 0 | 407 | Flow framework |
| `macro_field_parameter.vpr` | unknown field `$field$` | 17 | 1 | 420 | reachability preamble |
| `quasihavoc.vpr` | `quasihavoc`, `quasihavocall` | 17 | 0 | 437 | Voila |
| *(fixed: `passing/parsing/chained_comparison_in_precondition.vpr`)* | cannot unify `Bool` and a number | 13 | 9 | 450 | `Vi/viper/dp` |
| `forperm.vpr` | unsupported construct: `forperm` | 13 | 13 | 463 | RSL2Viper |
| *(fixed: `passing/marco_benchmark/acc_in_let.vpr`)* | unsupported pure expression: a permission in a pure expression | 9 | 5 | 472 | Gobra |
| *(fixed: `passing/permissions/int_times_perm_amount.vpr`)* | cannot unify `Int` and `Perm` | 7 | 4 | 479 | 2vyper |
| *(no case)* | 11 smaller errors, listed below | 26 | 2 | 505 | |


The pair `[A, B]` itself is supported in statements, loop invariants, method
contracts and function contracts (there without permissions in the precondition)
since this table was measured. `inhale_exhale_expression.vpr` stays because it
uses `perm` in a contract, which is still rejected. How many of the 178 files
remain blocked has not been measured again.

`exists` is supported since then as well (`tests/cases/passing/exists/`). The
program that stood for its row is gone: it asserted that some `s[i]` equals
`s[0]`, with the trigger `{ s[i] }`. `s[0]` occurs only in the quantifier's
body, where the trigger does not match it. Silicon does not prove it either.

### Not reduced

- **Ru2 lifetime tokens** (`insufficient permission`, 27 files, all sole):
  the failing exhale is a `lft_tok_sep_return$N` call or the exhale of the
  full `LifetimeToken` amount at the end of the method. Example:
  `Ru2/new/viper_programs/004/purification.rs_m_test5_fail-MemorySafety-Regular-MemorySafety`.
  It needs the whole method: cutting it after any earlier statement makes it
  verify, and the take/return pattern on its own (with `newlft`, symbolic
  amounts `p / 24`, `intersect(Set(..))` lifetimes) verifies too. The file
  takes about 2 minutes, which makes delta reduction slow.
- **`assertion failed`** (26 files): 15
  Nagini recursive functions fail `#requires` (`fib`, `fib4__rec`,
  `popcount`, ...). A reduction to the `int___ge__(n, __prim__int___box__(0))`
  subtype obligation verifies. The others are the single-file reductions in
  the next section.
- **`cannot find callable`** (40 files): mostly preamble files of
  `Rea/reachability` and `Flo/` that are not complete programs (for example
  `_preambles/common/zopg` uses `exists_DEP` without declaring it).
- **11 smaller errors** (26 files): `Undefined variable` (7, RSL2Viper),
  `undeclared type` (7, preambles and Dafny-book chapter 10),
  `` `child` is a macro, not a field`` (4, reachability), `cannot unify Perm and Int` (4, RSL2Viper), purify:
  deref outside footprint (3, the PVL kernels; fixed, see below), and one file each for
  `insufficient permission`, a heap read in a nested quantifier, a `wildcard`
  literal, a quantified permission in `assert` / `assume` and a sibling-scope
  redeclaration (fixed, see `tests/cases/passing/sibling_scope_redeclaration.vpr`).
- **Timeouts** (61 files): a case that times out would only slow the suite
  down. With 8 files at a time, some of them may finish alone.

## Reasoning gaps (reduced from single benchmark files)

These files are still in the list and still fail as described, but with other
errors as well, so they are not ranked above.

| Case | Error | Source |
|---|---|---|
| `field_permission_implies_non_null.vpr` | assertion failed: `acc(t.h)` does not give `t != null` | AVLTree.nokeys `rebalance*` |
| `function_through_nested_fold.vpr` | assertion failed | linkedlists `append`, `insert` |
| `recursive_call_in_own_postcondition.vpr` | assertion failed | VerCors `Util.isPrefix` and its lemmas |
| `unfolding_reads_permission_held_outside_predicate.vpr` | insufficient permission | AVLTree.iterative `has` (invariant; this file is not in the current export) |
| `../domain_tag_exhaustiveness_with_partial_arg.vpr` (existing) | assertion failed | Dafny-book chap04 `Eval`, `EvalList` |
| `5_unfolding_in_quantifier.vpr` | unsupported: `unfolding` inside a quantifier | linkedlists `test02` |

- `PP/mpp/toplas_p3_no_heap/pldi16_so_PokerHand_true` (`compare`): Silicon
  needs over 100 s, too slow as a reduction oracle. Helium fails the
  invariant-preservation check of the method's second loop, yet verifies that
  loop extracted into a method of its own, so the cause depends on the
  surrounding method.
