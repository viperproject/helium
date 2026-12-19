[Map](README.md) · [Worked example](walkthrough.md) · [Boundaries](modules.md) · **Invariants**

# Invariant index

A **contract** connects a producer and a consumer. If it changes, check
both sides in the [module map](modules.md). An **internal invariant** is
something the owner should be able to preserve behind that interface.
These are obligations for maintainers. The links explain enforcement and
[known gaps](modules.md#where-the-boundaries-leak).

[Contracts](#contracts) · [Internal invariants](#internal-invariants)

## Contracts

| Owner | Invariant | What to preserve |
|---|---|---|
| Front end | [`RETRY-PROGRESS`](front-end.md#retry-progress) | A retry removes at least one new unit |
| Front end | [`UNIT-NAME-AGREEMENT`](front-end.md#unit-name-agreement) | Map errors to a [removable unit](front-end.md#open-questions) |
| Front end | [`NO-LOCAL-SHADOWS-GLOBAL`](front-end.md#no-local-shadows-global) | Check local names against globals and labels |
| Front end | [`LOCALS-UNIQUE-PER-METHOD`](front-end.md#locals-unique-per-method) | Give distinct method locals distinct names |
| Front end | [`PURE-FORALL-TRIGGERS`](front-end.md#pure-forall-triggers) | Require covering groups for pure source quantifiers |
| VMIR | [`PC-IS-DELTA`](translate-vmir.md#pc-is-delta) | Body instructions carry the extra guards beyond their block cube |
| VMIR | [`BLOCKS-TOPOLOGICAL`](translate-vmir.md#blocks-topological) | Visit predecessors before their successors |
| VMIR | [`PERM-TEMPS-BLOCK-LOCAL`](translate-vmir.md#perm-temps-block-local) | Permission temporaries stay in the block that defines them |
| VMIR | [`SCC-DEPENDENCY-FIRST`](translate-vmir.md#scc-dependency-first) | Dependencies come first and only functions may form cycles |
| VMIR | [`METHODS-ARE-SINKS`](translate-vmir.md#methods-are-sinks) | Resolve method calls through contract resources |
| Driver | [`FAILED-MEMBER-NO-CERTIFICATE`](driver.md#failed-member-no-certificate) | Only successes enter `fn_certs`. [Batch caveat](driver.md#open-questions) |
| Driver | [`BATCH-NO-SELF-UNFOLD`](driver.md#batch-no-self-unfold) | Share postconditions while limiting recursive calls to twins |
| Driver | [`FUNCTIONS-BEFORE-METHODS`](driver.md#functions-before-methods) | Schedule non-method groups first |
| Driver | [`CERTS-ADD-ONLY`](driver.md#certs-add-only) | Rebuild terms without copying the callee’s equivalence classes |
| Driver | [`ASSUME-NOT-RECORDED`](driver.md#assume-not-recorded) | Keep the body’s own precondition out of the recipe |
| Driver | [`ENSURES-ONLY-EXPORT`](driver.md#ensures-only-export) | Derive the exported postcondition from ensures |
| Driver | [`FOOTPRINT-ONLY-READS`](driver.md#footprint-only-reads) | Resolve certificate reads inside the footprint |
| Driver | [`AXIOMS-TRUSTED`](driver.md#axioms-trusted) | Skip well-definedness checks for axiom assertions |
| Driver | [`ONE-REGISTRY-PER-RUN`](driver.md#one-registry-per-run) | Use the same function identities when replaying definitions |
| Heap | [`REGION-RELATIVE`](heap.md#region-relative) | A use must establish that it reaches the heap’s region |
| Heap | [`AMOUNTS-NON-NEGATIVE`](heap.md#amounts-non-negative) | Establish valid amounts and positive resource scales |
| Heap | [`NO-JOIN-IN-CERT-WALK`](heap.md#no-join-in-cert-walk) | Keep joins, sums and writes outside certificate recording |
| Heap | [`INJECTIVITY-BEFORE-INVERSE`](heap.md#injectivity-before-inverse) | Check injectivity or rely on an established resource certificate |
| Prover and Z3 | [`PROVER-FALSE-CONSERVATIVE`](prover.md#prover-false-conservative) | A negative answer leaves the goal unproved |
| Prover and Z3 | [`GUARDED-ASSUMPTIONS-ONLY`](prover.md#guarded-assumptions-only) | Preserve the guards on facts that enter the live graph |
| Prover and Z3 | [`THROWAWAY-IDS-DONT-LEAK`](prover.md#throwaway-ids-dont-leak) | Scope ID-based state to the graph that allocated it. [Memo risk](prover.md#open-questions) |
| E-graph | [`GRAPH-LOCAL-IDS`](egraph.md#graph-local-ids) | Preserve term identity within each graph |
| E-graph | [`REBUILD-AFTER-BATCH`](egraph.md#rebuild-after-batch) | Synchronize before relying on congruence or folding |
| E-graph | [`PAIRED-APPLICATION-ROWS`](egraph.md#paired-application-rows) | Provide an application row for every depth row with the same key |
| E-graph | [`INCONSISTENT-IS-IN-GRAPH`](egraph.md#inconsistent-is-in-graph) | Represent contradiction by equating true and false |
| E-graph | [`KNOWN-MERGES-LITERAL`](egraph.md#known-merges-literal) | Connect folded values to their literal classes |
| Instances | [`FUNCTION-AXIOMS-TOKEN-GATED`](instances.md#function-axioms-token-gated) | Guard the definition and postcondition with the call token |
| Instances | [`NO-ASSUME-IN-QUANTIFIER-BODY`](instances.md#no-assume-in-quantifier-body) | Keep assumptions out of quantifier recipes at the producer |

## Internal invariants

| Owner | Invariant | What to preserve |
|---|---|---|
| Front end | [`UNITS-BEFORE-INTERNING`](front-end.md#units-before-interning) | Compute units on the original parsed names |
| VMIR | [`SLOT-FILLED-ONCE`](translate-vmir.md#slot-filled-once) | Complete each reserved slot once on success |
| Driver | [`DEPENDENTS-SKIPPED`](driver.md#dependents-skipped) | Propagate skips along external group dependencies |
| Driver | [`FORALL-WD-ISOLATED`](driver.md#forall-wd-isolated) | Isolate quantifier well-definedness checks |
| Heap | [`PRESENCE-GATES-AMOUNT`](heap.md#presence-gates-amount) | Read amounts under the holder’s presence |
| Heap | [`CONSOLIDATE-BEFORE-PAIRING`](heap.md#consolidate-before-pairing) | Reconcile address classes before matching chunks |
| Heap | [`STALE-VALUE-ONLY-UNDER-POSITIVE-SHARE`](heap.md#stale-value-only-under-positive-share) | Require a positive share to use a retained value |
| Heap | [`LOCATION-AXIOMS-GATED`](heap.md#location-axioms-gated) | Restrict bound and non-aliasing facts to the relevant paths |
| Heap | [`SELECT-ARMS-EXCLUSIVE`](heap.md#select-arms-exclusive) | Interpret permission leaves as alternatives |
| Heap | [`QP-ADDRESS-GATE`](heap.md#qp-address-gate) | Check that the inverse maps back to the queried address |
| Heap | [`AMOUNT-MIRRORS-QP-PERM-AT`](heap.md#amount-mirrors-qp-perm-at) | Compute identical amounts for access and agreement |
| Heap | [`TAKEN-APPEND-ONLY`](heap.md#taken-append-only) | Preserve the common debit prefix across copies |
| Heap | [`AGREE-BEFORE-TAKE`](heap.md#agree-before-take) | Relate the values of overlapping shares before a transfer |
| Heap | [`WILDCARD-BY-PROVENANCE`](heap.md#wildcard-by-provenance) | The leaf records whether a permission is a wildcard |
| Prover and Z3 | [`CUBE-GUARDED-EXPORT`](prover.md#cube-guarded-export) | Include the block cube when exporting a proof |
| Prover and Z3 | [`SCRATCH-READ-UNDER-OWN-CUBE`](prover.md#scratch-read-under-own-cube) | Justify every assumption of the reused scratch |
| Prover and Z3 | [`IMPORT-RAW-IDS`](prover.md#import-raw-ids) | Import original terms by their stable IDs |
| Prover and Z3 | [`FAILED-QUERY-MEMO`](prover.md#failed-query-memo) | Treat cached failures only as reasons to give up |
| E-graph | [`SAME-ROOTS-AND-VALUES`](egraph.md#same-roots-and-values) | Agree on representatives and class value merges after synchronization |
| E-graph | [`SETTLED-ONLY-AFTER-CLOSURE`](egraph.md#settled-only-after-closure) | Invalidate on mutation and keep early goal stops out of the cache |
| Instances | [`FORALL-INSTANCES-GATED`](instances.md#forall-instances-gated) | Assert each body under its quantifier |
| Instances | [`EXACT-INSTANCE-KEYS`](instances.md#exact-instance-keys) | Compare complete keys for one-time actions |
| Instances | [`GENERATION-FOLLOWS-TERMS`](instances.md#generation-follows-terms) | Measure the depth of the terms used by the match |

---

[Front end](front-end.md) · [VMIR](translate-vmir.md) · [Driver](driver.md) · [Heap](heap.md) · [Prover](prover.md) · [E-graph](egraph.md) · [Instances](instances.md)
