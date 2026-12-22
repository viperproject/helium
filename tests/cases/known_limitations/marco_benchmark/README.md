# marco_benchmark known limitations

What Helium cannot do yet on the `marco_benchmark-importResolved` suite of
[HeliumBenchmarkData](https://github.com/The-Ray-Man/HeliumBenchmarkData), with a
minimal program for each cause that could be reduced.

The numbers come from the benchmark run of `c531250c` (2026-12-22), compared with
Silicon's latest verdict on the same file, 600 s timeout. The suite has 4034
different files.

| Helium | Silicon | Files | |
|---|---|---|---|
| verified | verified | 2970 | correct |
| failed | failed | 455 | correct |
| rejected | invalid program | 118 | correct, see [below](#not-counted) |
| **undecided** | **verified** | **265** | **wrong** |
| **undecided** | **failed** | **85** | **wrong** |
| **failed** | **verified** | **73** | **wrong** |
| any | timeout or crash | 68 | nothing to compare with |

No file verifies in Helium and fails in Silicon.

The 423 files with a wrong answer fall into two groups:

- **[Unsupported](#unsupported)** (365 files): the file uses a construct that
  Helium rejects. The member that uses it, and everything that depends on it, is
  not verified.
- **[Incomplete](#incomplete)** (73 files): Helium accepts the member but does
  not find a proof that Silicon finds.

15 files are in both groups.

Every program in this directory fails in Helium with the error in its header and
verifies in Silicon. When one starts to verify, the suite fails: move it to
`tests/cases/passing/` and remove its row here.

## Unsupported

- **Files**: files that report the error at least once.
- **Only cause**: files that report nothing else.
- **Cumulative**: files left without any error once this row and all rows above
  it are supported.

Supporting one construct can reveal an error it hid, so the last two are upper
bounds.

| Construct | Files | Only cause | Cumulative | Main sources | Case |
|---|---|---|---|---|---|
| `forperm` | 139 | 133 | 133 | Nagini (124), RSL2Viper (13) | `forperm.vpr` |
| `old` in a trigger, other than an unlabelled `old` around a function call | 77 | 75 | 208 | Prusti (73) | `trigger_old.vpr` |
| Quantifier without a trigger | 65 | 53 | 261 | Mendel (45), `Vi/viper` (8), 2vyper (7) | `axiom_without_trigger.vpr` |
| Magic wands: `--*`, `package`, `apply` | 36 | 35 | 296 | Prusti pledges (34) | `magic_wand.vpr` |
| Macro body with a name that is only known where the macro is used | 17 | 14 | 310 | Reachability (12), flow framework (5) | `macro_body_with_unresolved_name.vpr`, `macro_field_parameter.vpr` |
| `perm` inside a quantifier | 14 | 10 | 323 | 2vyper | `../qp/4_perm_in_quantifier.vpr` |
| Names that clash or get lost when a macro is expanded | 11 | 6 | 331 | Flow framework (5), RSL2Viper (3), `Vi/viper/dp` (3) | `macro_bound_variable_clash.vpr`, `macro_name_argument.vpr` |
| Circular dependency through a predicate or a precondition | 7 | 4 | 337 | `Vi/viper` | `../../unsupported/circular_dependency/` |
| Quantified permission in `assert` / `assume` | 4 | 1 | 341 | 2vyper (3), Gobra (1) | `quantified_permission_in_assert.vpr` |
| `define` inside a method body | 3 | 2 | 344 | `Vi/viper` | `local_define.vpr` |
| `acc(.., wildcard)` in `assert` | 3 | 2 | 347 | `Vi/viper` (VerCors output) | `wildcard_in_assert.vpr` |
| Heap read in a nested quantifier | 2 | 0 | 349 | Nagini | `../qp/3_nested_quantifier_heap_read.vpr` |
| `unfolding` inside a quantifier | 2 | 0 | 349 | Prusti (1), `Vi/viper` (1) | `unfolding_in_quantifier.vpr` |
| `perm` in a contract | 2 | 1 | 350 | Nagini | `perm_in_contract.vpr` |
| `let` that reuses a name from a block that has ended | 1 | 0 | 350 | Gobra | `let_reuses_inner_scope_name.vpr` |

The other 15 files also have a failed proof, so they stay wrong until that is
fixed as well.

## Incomplete

| Missing reasoning | Error | Files | Where | Case |
|---|---|---|---|---|
| Definition of a function at a quantified variable | assertion failed | 5 | `Vi/viper/dp`: `frog_dp`, `med_dp`, `frogVar_dp`, `RC_general_dp_seqs`, `dpRodCut_general_arrays` | `recursive_function_in_quantified_goal.vpr` |
| Quantified permission over a sequence stored in a field | insufficient permission | 5 | VerCors kernels in `Vi/viper/quantifiedpermissions/third_party`: `max-two-range`, `test_binomial_auto`, `test_forward_dep_pvl`, `test_kernel_example_pvl`, `test_kernel_example_v2_pvl` | `quantified_permission_over_field_sequence.vpr` |
| Call in a postcondition whose precondition quantifies over a set | snap value outside footprint | 4 | Flow framework: `b-tree`, `composite`, `dijkstra`, `pip` | `set_function_in_postcondition.vpr` |
| Permission amount given by a function, under a quantifier | insufficient permission | 4 | Prusti binary searches in `Ru1/prusti/verify_overflow/pass` | `permission_amount_from_function.vpr` |
| Call whose precondition needs a permission only conditionally | snap value outside footprint | 1 | Nagini `secc-ct.py` (`abs_max_list`) | `conditional_precondition_permission.vpr` |
| `old` read covered through an alias | deref outside footprint | 1 | `arrays_quickselect_rec_index-shifting` (`swap`) | `old_read_through_alias.vpr` |
| `a != b` from permission amounts collected in two branches | assertion failed | 1 | `test_backward_dep_c` | `disequality_from_split_permission.vpr` |
| `acc(t.f)` implies `t != null` | assertion failed | 1 | `0075_AVLTree.nokeys` (`rebalance*`) | `field_permission_implies_non_null.vpr` |
| Function through a nested `fold` | assertion failed | 1 | `linkedlists` (`append`, `insert`) | `function_through_nested_fold.vpr` |
| Recursive call in the function's own postcondition | assertion failed | 1 | VerCors `RedBlack/Util.java` | `recursive_call_in_own_postcondition.vpr` |
| Not reduced | | 49 | [below](#not-reduced) | |

A case shows the first gap of a file. Closing it does not have to make the whole
file verify: the five `Vi/viper/dp` files, for example, fail a later check once
the base case is asserted.

### Not reduced

- **Prusti raw pointers and slices** (20 files, assertion failed): `array_list`
  (10), `realloc3` (5), `realloc2` (2), `bam_load` (2) and `bool.rs` (1), all in
  `Ru2/new/viper_programs`.
- **Prusti lifetime tokens** (9 files, insufficient permission): `purification`
  (3) and `branch` (6) in `Ru2/new/viper_programs`. The failing check is the
  precondition of `lft_tok_sep_return$N` or `endlft`.
- **`Vi/viper`** (8 files, assertion failed): `coins_dp`, `lis_dp`, `frog_memo`,
  `fib_memo_arr`, `graph-copy`, `arraylist-quantified-permissions`,
  `sequence_incompletenesses`, `testHistogram`.
- **Nagini** (5 files): `007-filter_by_substring.py` (`InArray`) and
  `029-filter_by_prefix.py` (`starts__with`), both functions that quantify over
  list elements; `secc-db-pred.py`, `secc-encrypt.py` and `secc-cddc.py`.
- **Gobra** (5 files): `chap10`, `list_of_interfaces`, `pair_insertion_sort`,
  `relaxed_prefix`, `scion_select_getInterfaceState`.
- **Single files** (2): Prusti's `bisect.rs`, and `pldi16_so_PokerHand_true`
  (`compare`) in `PP/mpp`.

## Not counted

- **Invalid programs** (118 files). Silicon rejects these before it verifies
  anything, so rejecting them is the correct answer: 49 Voila files use `perm`
  inside `forperm`, 44 Dafny-book files (`DaV/viper`) declare a function called
  `asserting`, and 25 have undeclared or duplicate names, malformed triggers or
  syntax errors.
  The Voila files also use `quasihavoc` and `quasihavocall`, which Helium does not
  support (`quasihavoc.vpr`).
- **No verdict from Silicon** (68 files): it timed out on 65 and crashed on 3.
  Helium verifies 23 of them, fails 26 and does not decide 19.
- Files are compared as a whole. A file that both tools fail counts as correct,
  even if Helium fails more members than Silicon.
