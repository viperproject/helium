[← Architecture map](README.md) · [① Front end](front-end.md) · [② Translate + VMIR](translate-vmir.md) · [③ Driver](driver.md) · [④ Heap](heap.md) · [⑤ Prover](prover.md) · [⑥ Rewriting + Z3](rewrite-z3.md) · **★ Invariants**

# Invariant index

Every named invariant, grouped by what it protects. Click a name for its
statement, where it is established, and what relies on it.

Status: ✅ holds as far as we know · ⚠️ known gap, see the part's *Open questions* · ❔ unconfirmed

## Soundness: nothing false gets proven

| Invariant | One line | Part | Status |
|---|---|---|---|
| [`PROVER-FALSE-CONSERVATIVE`](prover.md#prover-false-conservative) | A shortcut either proves or gives up | ⑤ | ✅ |
| [`GUARDED-ASSUMPTIONS-ONLY`](prover.md#guarded-assumptions-only) | Path facts enter the live graph only as `guards ⇒ fact` | ⑤ | ✅ |
| [`CUBE-GUARDED-EXPORT`](prover.md#cube-guarded-export) | In-block verdicts are recorded under the full cube | ⑤ | ✅ |
| [`SCRATCH-NO-PRIVATE-FACTS`](prover.md#scratch-no-private-facts) | No fact can be assumed in the scratch alone | ⑤ | ✅ |
| [`SCRATCH-READ-UNDER-OWN-CUBE`](prover.md#scratch-read-under-own-cube) | The scratch is read only under the cube it assumed | ⑤ | ✅ |
| [`IMPORT-RAW-IDS`](prover.md#import-raw-ids) | Live ids reach the scratch uncanonicalized | ⑤ | ✅ |
| [`THROWAWAY-IDS-DONT-LEAK`](prover.md#throwaway-ids-dont-leak) | Id-keyed state never outlives a clone | ⑤ | ⚠️ `proven_imps` |
| [`CERTS-ADD-ONLY`](driver.md#certs-add-only) | Certificates carry terms, not e-classes | ③ | ✅ |
| [`FAILED-MEMBER-NO-FACTS`](driver.md#failed-member-no-facts) | A failed function exports nothing | ③ | ⚠️ recursive batches |
| [`ASSUME-NOT-RECORDED`](driver.md#assume-not-recorded) | A body's `requires` stays out of its certificate | ③ | ✅ |
| [`ENSURES-ONLY-EXPORT`](driver.md#ensures-only-export) | Only `ensures` is exported | ③ | ✅ |
| [`FOOTPRINT-ONLY-READS`](driver.md#footprint-only-reads) | A certificate reads only inside its footprint | ③ | ✅ |
| [`FORALL-WD-ISOLATED`](driver.md#forall-wd-isolated) | Well-definedness checks of quantifiers run in a clone | ③ | ✅ |
| [`AXIOMS-TRUSTED`](driver.md#axioms-trusted) | Axiom bodies are not checked | ③ | ✅ (by design) |
| [`FORALL-INSTANCES-GATED`](rewrite-z3.md#forall-instances-gated) | Instances are released only by a true quantifier | ⑥ | ✅ |
| [`FUNCTION-AXIOMS-TOKEN-GATED`](rewrite-z3.md#function-axioms-token-gated) | Function facts sit behind `f%pre` | ⑥ | ✅ |
| [`ASSUME-STEPS-UNGUARDED`](rewrite-z3.md#assume-steps-unguarded) | No pc-carrying `Assume` in a quantifier body | ⑥ | ❔ |
| [`DROP-RULES-MONOTONE`](rewrite-z3.md#drop-rules-monotone) | Dropping rules only loses proofs | ⑥ | ✅ |
| [`PRESENCE-GATES-AMOUNT`](heap.md#presence-gates-amount) | Amounts are read only with their presence | ④ | ✅ |
| [`REGION-RELATIVE`](heap.md#region-relative) | Heap use proves the heap's region | ④ | ✅ |
| [`STALE-VALUE-ONLY-UNDER-POSITIVE-SHARE`](heap.md#stale-value-only-under-positive-share) | Old values are read only under `0 < perm` | ④ | ✅ |
| [`LOCATION-AXIOMS-GATED`](heap.md#location-axioms-gated) | Bound and non-aliasing axioms are gated | ④ | ✅ |
| [`SELECT-ARMS-EXCLUSIVE`](heap.md#select-arms-exclusive) | Permission-tree arms are alternatives | ④ | ✅ |
| [`AMOUNTS-NON-NEGATIVE`](heap.md#amounts-non-negative) | Amounts are checked ≥ 0 before they reach the heap | ④ | ✅ |
| [`INJECTIVITY-BEFORE-INVERSE`](heap.md#injectivity-before-inverse) | Inverse axioms only after injectivity | ④ | ✅ |
| [`QP-ADDRESS-GATE`](heap.md#qp-address-gate) | QP amounts are sound for any inverse | ④ | ✅ |
| [`AMOUNT-MIRRORS-QP-PERM-AT`](heap.md#amount-mirrors-qp-perm-at) | Two amount builders must agree exactly | ④ | ✅ (runtime check available) |
| [`AGREE-BEFORE-TAKE`](heap.md#agree-before-take) | Values are tied before a share moves | ④ | ✅ |
| [`WILDCARD-BY-PROVENANCE`](heap.md#wildcard-by-provenance) | Wildcard-ness is structural | ④ | ✅ |

## Termination

| Invariant | One line | Part | Status |
|---|---|---|---|
| [`BATCH-NO-SELF-UNFOLD`](driver.md#batch-no-self-unfold) | Recursive calls go to limited twins | ③ | ✅ |
| [`SCC-DEPENDENCY-FIRST`](translate-vmir.md#scc-dependency-first) | Only function-only cycles exist | ② | ✅ |
| [`METHODS-ARE-SINKS`](translate-vmir.md#methods-are-sinks) | Nothing depends on a method body | ② | ✅ |

## Structural: the shapes later stages assume

| Invariant | One line | Part | Status |
|---|---|---|---|
| [`PC-IS-DELTA`](translate-vmir.md#pc-is-delta) | `Inst.pc` is a delta over the block cube | ② | ✅ |
| [`BLOCKS-TOPOLOGICAL`](translate-vmir.md#blocks-topological) | Predecessors precede their blocks | ② | ✅ (debug check only) |
| [`PERM-TEMPS-BLOCK-LOCAL`](translate-vmir.md#perm-temps-block-local) | Permission temps never cross blocks | ② | ✅ (checked) |
| [`SLOT-FILLED-ONCE`](translate-vmir.md#slot-filled-once) | Every declaration slot is filled exactly once | ② | ✅ (checked) |
| [`FUNCTIONS-BEFORE-METHODS`](driver.md#functions-before-methods) | All certificates exist before methods run | ③ | ✅ |
| [`ONE-REGISTRY-PER-RUN`](driver.md#one-registry-per-run) | Function ids are stable across units | ③ | ✅ |
| [`CONSOLIDATE-BEFORE-PAIRING`](heap.md#consolidate-before-pairing) | Consolidate before pairing chunks | ④ | ✅ (asserted) |
| [`TAKEN-APPEND-ONLY`](heap.md#taken-append-only) | Set copies share a debit prefix | ④ | ✅ |
| [`NO-JOIN-IN-CERT-WALK`](heap.md#no-join-in-cert-walk) | Certificate walks are straight-line | ④ | ✅ |
| [`INCONSISTENT-IS-IN-GRAPH`](prover.md#inconsistent-is-in-graph) | Inconsistency merges `true` and `false` | ⑤ | ✅ |
| [`KNOWN-MERGES-LITERAL`](prover.md#known-merges-literal) | Known classes merge with their literal | ⑤ | ✅ |
| [`SORTED-RULE-LITERALS`](rewrite-z3.md#sorted-rule-literals) | Literal-producing rules are per sort | ⑥ | ✅ |
| [`BUCKET-RULES-RECHECK-SEARCHER`](rewrite-z3.md#bucket-rules-recheck-searcher) | Bucket appliers see matched classes only | ⑥ | ✅ |

## Front end: what the input looks like

| Invariant | One line | Part | Status |
|---|---|---|---|
| [`PARSE-ONLY-FATAL`](front-end.md#parse-only-fatal) | Failures reject units, not files | ① | ✅ (with listed exceptions) |
| [`UNIT-NAME-AGREEMENT`](front-end.md#unit-name-agreement) | All stages name units the same way | ① | ✅ |
| [`UNITS-BEFORE-INTERNING`](front-end.md#units-before-interning) | Units are computed once, up front | ① | ✅ |
| [`NO-LOCAL-SHADOWS-GLOBAL`](front-end.md#no-local-shadows-global) | Locals never reuse global names | ① | ✅ |
| [`LOCALS-UNIQUE-PER-METHOD`](front-end.md#locals-unique-per-method) | Locals are unique within a method | ① | ✅ |
| [`TRIGGERS-EXPLICIT`](front-end.md#triggers-explicit) | Every quantifier has explicit triggers | ① | ✅ |

## Performance and completeness only

These can cost proofs or time, never soundness.

| Invariant | One line | Part | Status |
|---|---|---|---|
| [`GOAL-STOP-THROWAWAY-ONLY`](prover.md#goal-stop-throwaway-only) | Early-stopping runs happen only on clones | ⑤ | ✅ |
| [`CLEAN-INVALIDATED-ON-CHANGE`](prover.md#clean-invalidated-on-change) | The fixpoint cache is cleared on change | ⑤ | ⚠️ direct graph writes |
| [`FAILED-Z3-MEMO-ONLY-COMPLETENESS`](rewrite-z3.md#failed-z3-memo-only-completeness) | Failed-query memo only loses proofs | ⑥ | ✅ |
