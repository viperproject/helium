# Working on Helium

## Design

- Give each logical component a clear responsibility and a narrow interface.
  Hide implementation decisions that should be free to change independently
  of callers. The component should be able to maintain its own invariants
  without callers coordinating updates to its internal state.
- Decide who owns data by tracing where it is created, used and changed.
  Justify each use of cloning, shared ownership or interior mutability.
  Would it still be necessary if you changed how data flows through the
  program? If the current design creates the need, revisit the design.
- Helium's own proof procedures must terminate and avoid exponential
  worst-case cost, even if that means sending more goals to Z3. Leave
  general-purpose search such as CDCL to Z3. For example, avoid a tier that
  splits on known disjunctions.
- Avoid arbitrary limits. When a computation scales poorly, consider both
  how to handle the full workload efficiently and how to reduce the work
  required in the first place. Justify any bound needed for termination.
- Fix the class of bug, not the failing program. For a soundness bug, find the
  implicit contract a caller could violate and make it explicit in the types
  or interface, ideally so that the wrong call does not compile.
- Make bugs visible. If a case should never happen, fail loudly with a message
  saying which assumption broke. Do not add a fallback that lets the program
  carry on, because it hides the bug and can make the verifier unsound.
- Base a proof rule on what a program means, not on how the program is written.
  For example, a rule that needs a range to be finite must not search the
  condition for `0 <= i && i < n`, because that misses `0 <= i && 2 * i < n`.
  State the fact as a goal and prove it. A syntactic check may save work, but
  must not change the verdict. To test a rule, rewrite a case in equivalent
  ways and check that the verdict stays the same.

## Checking verdicts

- Helium stops at the first failure in a member. Put independent negative
  checks in separate members and mark each intended failure with
  `//~ ERROR: <message>` on the line where the condition that does not hold
  starts, or of the call or `fold` that needs it. Mark any other error on the
  line that Helium reports. Start each `ensures`, `invariant` and side of an
  `&&` on its own line: then the suite confirms that the member verifies
  without the marked one. Elsewhere, such as at a call whose precondition has
  several conditions, confirm that yourself.
- To catch e-graph regressions that Z3 would hide, put `// suite: no-z3` on
  its own line in the case. Use `verify --suite` to reproduce the run.
- Check new proofs for vacuity. Negate the goal or insert `assert false` at
  the same reachable point, preserving the terms that trigger the axioms.
  A separate method can miss a local contradiction. Helium and Silicon have
  both accepted inconsistent Prusti encodings.

## Comparing performance

- Check per-member verdicts and `insts_processed` in `verify --json` before
  attributing a speedup to an optimisation. A drop in work can mean a member
  failed earlier. Compare `prove_inconsistent` and `prove_dead_block` with
  `prove_calls` to spot proofs that became vacuous.
- For small timing differences, repeat the comparison with both builds using
  `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1` to reduce code layout noise.

## Reviewing someone else's PR

Review comments may be about anything, however small. Verify each claim before
posting it. A mistaken comment sends the author after a problem that does not
exist and undermines trust in every other comment. Leave out what you cannot
verify, or ask it as a question.

## Before opening a PR (`review-loop`)

Run the review loop before opening any nontrivial PR, or on request.
Review one round at a time and keep the original scope fixed throughout.

1. Give a fresh, independent reviewer the intended behaviour, base and head
   refs, and the worktree path for any uncommitted changes. They can use a
   code review skill or equivalent if available.
2. Verify each finding yourself. Record what you fixed or left unchanged
   and why. A round with no substantive issues in scope is clean. End the
   loop there, even if the reviewer raised minor points.
3. If successive reviews keep finding problems, step back before making more
   local fixes. Look for a shared cause and consider whether a different
   design would prevent the whole class of errors.
4. If the same problems recur despite revisiting the design, or a fix would
   expand the scope, stop the loop. Leave the PR unopened and explain what
   still blocks it. Otherwise, fix the confirmed issues, rerun affected
   tests and return to step 1. Give the next reviewer a summary of all
   findings from every previous round. Explain what you fixed or ruled out
   and why, so they revisit those findings only if they have new evidence.

**After a clean round**, get one reader's-eye pass from a fresh reader who has
not reviewed the change. Leave out the implementation discussion. Do not make
the pass part of a review round. It has two steps:

1. Give them only the draft PR description, not the diff. From that alone they
   say in their own words what main does today and what is wrong with it, what
   changes, and what no longer works. Whatever they get wrong, have to guess or
   have to piece together is a finding. If they cannot answer after one
   reading, rewrite the description and give it to a new reader.
2. Then give them the final refs. They read the diff as a human reviewer
   would and flag, for example, unclear comments or docs, unexplained churn,
   needless complexity and discrepancies between the diff and the description.
   For changed output, check that the description includes a minimal input and
   relevant before-and-after excerpts.

Verify and address the feedback. Resume the review loop only if a fix changes
behaviour. If a rebase or conflict resolution changes the diff, have a fresh
reviewer read the updated version before opening the PR.

**In your final chat reply to the user**, include a “Borderline findings”
section. Cover findings from any round that a reasonable reviewer might
handle differently, including those you declined, addressed only in part
or resolved in a debatable way.
For each, explain the concern, its likely impact, what you did and why,
and any remaining uncertainty so the user can judge the decision. If there
were none, say so in one line.
