<sub>[← Map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · [③ Driver](driver.md) · [④ Heap](heap.md) · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · **★ Index**</sub>

# Invariant index

Choose an invariant to see its statement, where it is established and what
relies on it. **Contract** marks a rule shared across a [module boundary](modules.md).
**Internal** marks a rule the implementation maintains locally.

[Soundness](#soundness-nothing-false-gets-proven) · [Termination](#termination) · [Structure](#structural-the-shapes-later-stages-assume) · [Front end](#front-end-what-the-input-looks-like) · [Performance and completeness](#performance-and-completeness-only)

✅ Holds as far as we know · ⚠️ Known gap · ❔ Unconfirmed · — No recorded status

**Known gaps** link to the relevant part’s open questions. The unconfirmed
rule concerns [assumptions in quantifier bodies](rewrite-z3.md#open-questions).

## Soundness: nothing false gets proven

| Invariant | What must hold | Part · scope | Status |
|---|---|---|---|
| [`PROVER-FALSE-CONSERVATIVE`](prover.md#prover-false-conservative) | A shortcut either proves or gives up | ⑤ · Contract | ✅ |
| [`GUARDED-ASSUMPTIONS-ONLY`](prover.md#guarded-assumptions-only) | Path facts enter the live graph only as `guards ⇒ fact` | ⑤ · Contract | ✅ |
| [`CUBE-GUARDED-EXPORT`](prover.md#cube-guarded-export) | In-block verdicts are recorded under the full cube | ⑤ · Internal | ✅ |
| [`SCRATCH-NO-PRIVATE-FACTS`](prover.md#scratch-no-private-facts) | No fact can be assumed in the scratch alone | ⑤ · Internal | ✅ |
| [`SCRATCH-READ-UNDER-OWN-CUBE`](prover.md#scratch-read-under-own-cube) | The scratch is read only under the cube it assumed | ⑤ · Internal | ✅ |
| [`IMPORT-RAW-IDS`](prover.md#import-raw-ids) | Live ids reach the scratch uncanonicalized | ⑤ · Internal | ✅ |
| [`THROWAWAY-IDS-DONT-LEAK`](prover.md#throwaway-ids-dont-leak) | Id-keyed state never outlives a clone | ⑤ · Contract | ⚠️ [`proven_imps`](prover.md#open-questions) |
| [`CERTS-ADD-ONLY`](driver.md#certs-add-only) | Certificates carry terms, not e-classes | ③ · Contract | ✅ |
| [`FAILED-MEMBER-NO-FACTS`](driver.md#failed-member-no-facts) | A failed function exports nothing | ③ · Contract | ⚠️ [recursive batches](driver.md#open-questions) |
| [`ASSUME-NOT-RECORDED`](driver.md#assume-not-recorded) | A body's `requires` stays out of its certificate | ③ · Contract | ✅ |
| [`ENSURES-ONLY-EXPORT`](driver.md#ensures-only-export) | Only `ensures` is exported | ③ · Contract | ✅ |
| [`FOOTPRINT-ONLY-READS`](driver.md#footprint-only-reads) | A certificate reads only inside its footprint | ③ · Contract | ✅ |
| [`FORALL-WD-ISOLATED`](driver.md#forall-wd-isolated) | Well-definedness checks of quantifiers run in a clone | ③ · Internal | ✅ |
| [`AXIOMS-TRUSTED`](driver.md#axioms-trusted) | Axiom bodies are not checked | ③ · Contract | ✅ (by design) |
| [`FORALL-INSTANCES-GATED`](rewrite-z3.md#forall-instances-gated) | Instances are released only by a true quantifier | ⑥ · Internal | ✅ |
| [`FUNCTION-AXIOMS-TOKEN-GATED`](rewrite-z3.md#function-axioms-token-gated) | Function facts sit behind `f%pre` | ⑥ · Contract | ✅ |
| [`ASSUME-STEPS-UNGUARDED`](rewrite-z3.md#assume-steps-unguarded) | No pc-carrying `Assume` in a quantifier body | ⑥ · Contract | ❔ |
| [`DROP-RULES-MONOTONE`](rewrite-z3.md#drop-rules-monotone) | Dropping rules only loses proofs | ⑥ · Contract | ✅ |
| [`PRESENCE-GATES-AMOUNT`](heap.md#presence-gates-amount) | Amounts are read only with their presence | ④ · Internal | ✅ |
| [`REGION-RELATIVE`](heap.md#region-relative) | Heap use proves the heap's region | ④ · Contract | ✅ |
| [`STALE-VALUE-ONLY-UNDER-POSITIVE-SHARE`](heap.md#stale-value-only-under-positive-share) | Old values are read only under `0 < perm` | ④ · Internal | ✅ |
| [`LOCATION-AXIOMS-GATED`](heap.md#location-axioms-gated) | Bound and non-aliasing axioms are gated | ④ · Internal | ✅ |
| [`SELECT-ARMS-EXCLUSIVE`](heap.md#select-arms-exclusive) | Permission-tree arms are alternatives | ④ · Internal | ✅ |
| [`AMOUNTS-NON-NEGATIVE`](heap.md#amounts-non-negative) | Amounts are checked ≥ 0 before they reach the heap | ④ · Contract | ✅ |
| [`INJECTIVITY-BEFORE-INVERSE`](heap.md#injectivity-before-inverse) | Inverse axioms only after injectivity | ④ · Internal | ✅ |
| [`QP-ADDRESS-GATE`](heap.md#qp-address-gate) | QP amounts are sound for any inverse | ④ · Internal | ✅ |
| [`AMOUNT-MIRRORS-QP-PERM-AT`](heap.md#amount-mirrors-qp-perm-at) | Two amount builders must agree exactly | ④ · Internal | ✅ (runtime check available) |
| [`AGREE-BEFORE-TAKE`](heap.md#agree-before-take) | Values are tied before a share moves | ④ · Internal | ✅ |
| [`WILDCARD-BY-PROVENANCE`](heap.md#wildcard-by-provenance) | Wildcard-ness is structural | ④ · Internal | ✅ |

## Termination

| Invariant | What must hold | Part · scope | Status |
|---|---|---|---|
| [`BATCH-NO-SELF-UNFOLD`](driver.md#batch-no-self-unfold) | Recursive calls go to limited twins | ③ · Contract | ✅ |
| [`SCC-DEPENDENCY-FIRST`](translate-vmir.md#scc-dependency-first) | Only function-only cycles exist | ② · Contract | ✅ |
| [`METHODS-ARE-SINKS`](translate-vmir.md#methods-are-sinks) | Nothing depends on a method body | ② · Contract | ✅ |

## Structural: the shapes later stages assume

| Invariant | What must hold | Part · scope | Status |
|---|---|---|---|
| [`PC-IS-DELTA`](translate-vmir.md#pc-is-delta) | `Inst.pc` is a delta over the block cube | ② · Contract | ✅ |
| [`BLOCKS-TOPOLOGICAL`](translate-vmir.md#blocks-topological) | Predecessors precede their blocks | ② · Contract | ✅ (debug check only) |
| [`PERM-TEMPS-BLOCK-LOCAL`](translate-vmir.md#perm-temps-block-local) | Permission temps never cross blocks | ② · Contract | ✅ (checked) |
| [`SLOT-FILLED-ONCE`](translate-vmir.md#slot-filled-once) | Every declaration slot is filled exactly once | ② · Internal | ✅ (checked) |
| [`DEPENDENTS-SKIPPED`](driver.md#dependents-skipped) | A failed dependency blocks its users transitively | ③ · Internal | — |
| [`FUNCTIONS-BEFORE-METHODS`](driver.md#functions-before-methods) | All certificates exist before methods run | ③ · Contract | ✅ |
| [`ONE-REGISTRY-PER-RUN`](driver.md#one-registry-per-run) | Function ids are stable across units | ③ · Contract | ✅ |
| [`CONSOLIDATE-BEFORE-PAIRING`](heap.md#consolidate-before-pairing) | Consolidate before pairing chunks | ④ · Internal | ✅ (asserted) |
| [`TAKEN-APPEND-ONLY`](heap.md#taken-append-only) | Set copies share a debit prefix | ④ · Internal | ✅ |
| [`NO-JOIN-IN-CERT-WALK`](heap.md#no-join-in-cert-walk) | Certificate walks are straight-line | ④ · Contract | ✅ |
| [`INCONSISTENT-IS-IN-GRAPH`](prover.md#inconsistent-is-in-graph) | Inconsistency merges `true` and `false` | ⑤ · Contract | ✅ |
| [`KNOWN-MERGES-LITERAL`](prover.md#known-merges-literal) | Known classes merge with their literal | ⑤ · Contract | ✅ |
| [`SORTED-RULE-LITERALS`](rewrite-z3.md#sorted-rule-literals) | Literal-producing rules are per sort | ⑥ · Contract | ✅ |
| [`BUCKET-RULES-RECHECK-SEARCHER`](rewrite-z3.md#bucket-rules-recheck-searcher) | Bucket appliers see matched classes only | ⑥ · Internal | ✅ |

## Front end: what the input looks like

| Invariant | What must hold | Part · scope | Status |
|---|---|---|---|
| [`PARSE-ONLY-FATAL`](front-end.md#parse-only-fatal) | Failures reject units, not files | ① · Contract | ✅ (with listed exceptions) |
| [`UNIT-NAME-AGREEMENT`](front-end.md#unit-name-agreement) | All stages name units the same way | ① · Contract | ✅ |
| [`UNITS-BEFORE-INTERNING`](front-end.md#units-before-interning) | Units are computed once, up front | ① · Internal | ✅ |
| [`NO-LOCAL-SHADOWS-GLOBAL`](front-end.md#no-local-shadows-global) | Locals never reuse global names | ① · Contract | ✅ |
| [`LOCALS-UNIQUE-PER-METHOD`](front-end.md#locals-unique-per-method) | Locals are unique within a method | ① · Contract | ✅ |
| [`TRIGGERS-EXPLICIT`](front-end.md#triggers-explicit) | Every quantifier has explicit triggers | ① · Contract | ✅ |

## Performance and completeness only

These can cost proofs or time, never soundness.

| Invariant | What must hold | Part · scope | Status |
|---|---|---|---|
| [`GOAL-STOP-THROWAWAY-ONLY`](prover.md#goal-stop-throwaway-only) | Early-stopping runs happen only on clones | ⑤ · Internal | ✅ |
| [`CLEAN-INVALIDATED-ON-CHANGE`](prover.md#clean-invalidated-on-change) | The fixpoint cache is cleared on change | ⑤ · Contract | ⚠️ [direct graph writes](prover.md#open-questions) |
| [`FAILED-Z3-MEMO-ONLY-COMPLETENESS`](rewrite-z3.md#failed-z3-memo-only-completeness) | Failed-query memo only loses proofs | ⑥ · Internal | ✅ |
