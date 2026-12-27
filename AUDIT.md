# Independent Repository and Mathematics Audit

## Scope and provenance

This audit covers the checked-out repository at `0e27fd97f92a27a190e9f7d8f371f0618784d621` on the dedicated branch `audit/independent-math-audit`. The initial worktree was clean. The checkout is shallow and contains only that commit, so no earlier research history could be inspected.

The repository has three tracked files:

| File | Purpose |
|---|---|
| `README.md` | Describes the baseline and points to a separate five-exception project. |
| `baseline/higman_sims_baseline.json` | 77 blocks, graph data, and witnesses. |
| `baseline/verify_hs_integer.py` | Standard-library checker and its accompanying mathematical argument. |

There is no Lean project, test suite, dependency manifest, checksum manifest, manuscript, or other experiment in this checkout. The linked `rvsin8/tuza-five` repository is separate; it is not part of this audit's checked-out source. Its public README describes a 2026 preprint and calls one transfer result a candidate novelty with priority unconfirmed. A follow-up audit of that pinned project is recorded in [`FIVE_SIX_AUDIT.md`](FIVE_SIX_AUDIT.md); its results are not claims of this baseline repository.

## Beginner's guide to the mathematical claim

A graph consists of vertices joined by edges. A triangle is a set of three vertices with all three connecting edges present. A **triangle packing** is a collection of triangles that do not share edges; its maximum possible size is usually written `nu`. A **triangle cover** (also called a transversal) is a set of graph edges that touches every triangle; its minimum possible size is written `tau`.

Tuza's conjecture says that in every finite simple graph, `tau <= 2 nu`. In plain language, the fewest edges needed to hit every triangle should be no more than twice the largest number of pairwise edge-disjoint triangles.

The repository builds a graph `H` with 100 vertices and 1,100 edges from the Witt design `S(3,6,22)`, then adds one new vertex adjacent to every vertex of `H` (the **cone**). Since `H` is triangle-free, every triangle in the cone consists of the new apex and one edge of `H`. In this special construction:

* edge-disjoint triangles in the cone correspond exactly to a matching in `H`;
* a minimum triangle cover in the cone has the same size as a minimum vertex cover in `H`, which is `|V(H)| - alpha(H)`.

The certificate gives a perfect matching of size 50 and proves `alpha(H)=22`, so it obtains `(nu,tau)=(50,78)`. The ratio is `78/50 = 39/25 = 1.56`, below 2. This is a calibration example, **not** a counterexample to Tuza's conjecture.

## Inventory of claims and status

| Claim present or implied in the repository | Audit assessment |
|---|---|
| The 77 listed six-element blocks form an `S(3,6,22)` design. | The checker verifies valid blocks and that every 3-subset occurs exactly once. Exact finite computation. |
| Their construction gives the Higman–Sims graph with parameters `(100,22,0,6)`. | Reconstructed edge set, edge count, degree, and common-neighbor counts are checked exactly. Exact finite computation. |
| The graph is triangle-free and has `alpha=22`. | Triangle-freeness follows from the verified zero common neighbors of adjacent pairs. The checker verifies an independent set of size 22 and an upper bound using the independent-triple/Gram-matrix argument described in `PROOF_STATUS.md`. Exact finite computation plus an ordinary mathematical deduction; not Lean-verified. |
| The graph has a perfect matching of size 50. | Every listed edge is checked to be an edge and every one of 100 vertices appears exactly once. This proves a matching of size 50; 100 vertices give the matching upper bound. Exact certificate check. |
| The cone has `(nu,tau)=(50,78)`. | Follows from the matching/vertex-cover correspondence and `alpha=22`; the checker also validates the stored values and a size-78 covering by spokes. Mathematically supported by the reduction and finite checks, not formally verified. |
| The listed coloring has exactly one red edge per cone triangle. | The JSON states this witness descriptively. The baseline checker does not independently check a coloring object; the construction itself makes the claim immediate if base edges are red and spokes blue. It is a witness, not a new theorem. |
| Any result on bounded packing, equality cases, labelled transfer, or sharp thresholds. | No such theorem or conjecture is stated in the checked-out source. The README explicitly says the separate transfer work studies a different restriction. |

No counterexample search for general graphs, bounded-`nu` classes, or equality classifications is present or implied by this finite baseline.

## Work status and repository hygiene

**Completed here:** inspected all tracked files; checked the sole script and data; ran the stated command; computed a JSON SHA-256; and tested that four specific corruptions are rejected. Detailed commands and limits are in `EXPERIMENT_LOG.md`.

**Not present or not completed:** no Lean theorem was compiled; no arXiv paper was retrieved; no broad graph search or transfer theorem was checked; no separate published-result audit was possible from this checkout. The arXiv DNS failures and their effect on literature review are recorded in `NOVELTY_REVIEW.md`.

The current source uses only Python's standard library and integer/set operations; there is no floating-point calculation or solver dependency. No generated data or cache is tracked. A temporary Python bytecode cache created during the mutation test was removed. There is no `.gitignore` or checksum manifest, although the data file's digest is recorded in this audit. The shallow, one-commit history limits provenance review.

## Simulated adversarial referee reports

These are three separately framed review perspectives, not reports from three independent people or models.

### Reviewer A — Mathematician

The cone reduction is correct for finite simple graphs: each cone triangle corresponds to exactly one base edge; two such triangles share an edge precisely when their base edges share an endpoint. For covers, each selected spoke can be mapped to its base endpoint and each selected base edge to either endpoint, giving a vertex cover no larger than the triangle cover. Conversely, the spokes above a vertex cover hit every triangle. Thus both optima transfer as stated.

The independent-set bound is also coherent: after fixing `x` outside an independent set `I`, the sets `N(x) intersect N(y)` for `y` in `I` nonadjacent to `x` have size six, lie in `N(x) \\ I`, and pairwise intersect in two points when every independent triple has exactly two common neighbors. Their Gram matrix is `4 I + 2 J`, positive definite, so they are linearly independent and their count cannot exceed `22 - t`. This gives `|I| <= 22`. The finite graph facts are checked by code, not derived from a paper proof or formalization. No logical counterexample to the stated baseline was found. Do not extrapolate it to a theorem about general graphs.

### Reviewer B — Computational scientist

The checker is small, deterministic, and exact; its checks do more than compare stored summary numbers. It reconstructs the graph and checks all `77,000` independent triples. The matching and independent-set witnesses are explicitly validated. Four targeted input mutations all caused rejection.

Remaining reproducibility weaknesses: there is only one checker, the JSON has no checked-in checksum manifest, the source checkout is shallow, and the observed timing/resources are from only this environment. The `alpha_milp` field is a stored label, not an optimizer run; the proof does not rely on trusting it. The code's triangle-free flag is not trusted alone because the common-neighbor check implies triangle-freeness. No completeness claim for a broader search is justified.

### Reviewer C — Literature specialist

The checked-out README claims a known-object baseline and expressly disclaims novelty and counterexample status. Nothing in the checked-out files supports a new theorem or priority claim. The linked five-exception work labels its transfer a candidate novelty and priority unconfirmed; its own literature comparison is a researcher's comparison, not independent confirmation. Requested arXiv records could not be retrieved, so no theorem-number or priority comparison against them is made. Any originality statement about labelled transfer or a threshold remains pending a full, independently sourced literature review.

## Changelog

* Added `AUDIT.md`, `PROOF_STATUS.md`, `NOVELTY_REVIEW.md`, `EXPERIMENT_LOG.md`, and `NEXT_STEPS.md`.
* Follow-up: added `FIVE_SIX_AUDIT.md`, the independent exact checker `audit_five_six.py`, and `test_audit_five_six.py`.
* Adversarial refinement: reject duplicate input edges and count canonical odd cycles (48 cycles, 44 distinct supports; the intersection conclusion is unchanged).
* No pre-existing source file or dataset was modified. Nothing was committed or pushed in this follow-up.
