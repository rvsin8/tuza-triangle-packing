# Five-versus-Six Labelled-Transfer Audit

## Executive result

The separate source project is [`rvsin8/tuza-five`](https://github.com/rvsin8/tuza-five), audited at commit `1b4b7bac2e507a44a8b22fa6158cdfa6281ef8e9` (2026-12-22). Its LaTeX proof, finite certificates, and host example are present there, not in this repository.

I verified the repository's SHA-256 manifest, ran its full documented replay, and independently reimplemented exact checks for the 23-triangle six-exception obstruction. The obstruction is valid: it has `nu=10`, `tau=12`, requires at least six exceptional edges under the paper's assumptions, and admits no matching/cover-preserving labelled transfer to any simple triangle- and pentagon-free root graph. The finite group-lemma certificate also replays successfully.

**The full five-exception theorem is not classified as independently proved here.** Its finite group lemma is certificate-verified, but the remaining path-compression, lifting, and hand case arguments have no Lean proof and were not all independently formalized. The claim that five is the exact threshold for the stated transfer is strongly supported by the manuscript plus verified finite/host checks; its general positive direction remains **pending** an independent proof review. No search establishes that 23 is the smallest possible obstruction.

## Source and artifacts located

Pinned source: [`rvsin8/tuza-five`](https://github.com/rvsin8/tuza-five/tree/1b4b7bac2e507a44a8b22fa6158cdfa6281ef8e9/five-exceptions). The author labels the work a research preprint dated 21 December 2026; no journal publication, DOI, arXiv identifier, or external referee report is supplied in this checkout.

| Artifact | Role |
|---|---|
| `five-exceptions/Five.tex` and `Five.pdf` | Original theorem statement and proof; the sharpness argument is Section 7. |
| `five-exceptions/certificate/groups.cert.gz` | Eight finite proof trees for the three-row five-colour group lemma. |
| `five-exceptions/certificate/verify.cpp` | Standalone checker for all prescribed tree deductions and children. |
| `five-exceptions/certificate/groups.cpp` | Tree generator; replay compares its output with the checked-in certificate. |
| `five-exceptions/audit5/case5.bin.gz` and `audit5/verify.py` | Additional Python certificate for only the `(packing <= 3, cover >= 5)` row. |
| `five-exceptions/examples/host23.json` | Red/blue edge list defining the 15-vertex obstruction host. |
| `five-exceptions/examples/verify23.py`, `check.py`, `suspect.txt` | Exact host, triangle, packing/cover, interaction-graph, and odd-cycle checks/reduction data. |
| `five-exceptions/SHA256SUMS` and `reproduce.sh` | Integrity manifest and documented end-to-end replay. |

The paper says the 23-label example was reused from a preceding private threshold audit. That earlier search's source and complete discovery artifacts are not in the public project. `prior/discovery.tsv` is a bibliography-query log, not a graph-search certificate. `suspect.txt` records a reduced obstruction, not its discovery process.

## Exact theorem statement

Let `G` be a finite simple graph containing neither `K4` nor a wheel `W5` (a hub joined to a five-vertex rim forming a 5-cycle) as a subgraph. Let `F` be any family of distinct triangles of `G`. Define:

* `nu`: maximum number of pairwise edge-disjoint triangles in `F`;
* `tau`: minimum number of host edges meeting every triangle in `F`;
* `m(e)`: number of triangles of `F` containing host edge `e`.

Assume there is `S subset E(G)` with `|S| <= 5` such that (i) `m(e) <= 2` for every `e` outside `S`, and (ii) each triangle of `F` contains at most two edges outside `S` with multiplicity exactly two. There is no multiplicity bound on edges in `S`.

Theorem 1 asserts that there is a graph `P`, a disjoint union of isolated edges and odd cycles of length at least seven, and an injection `lambda:E(P)->F` such that:

1. the maximum matching number `mu(P)` equals `nu`;
2. the minimum vertex-cover number `b(P)` equals `tau`;
3. `|E(P)| <= |F|`; and
4. whenever two edges of `P` meet, their labels under `lambda` are triangles sharing a host edge.

The theorem says the threshold five is sharp: for six exceptional edges, even allowing **any** simple `P` with no triangles or pentagons, this transfer conclusion need not hold. The theorem's corollary is `3 tau <= 4 nu`; this is not Tuza's `tau <= 2 nu` conjecture and does not claim a counterexample to it.

The paper also states the following finite group lemma. A finite family of groups has nonempty (possibly repeated) supports on five colours and a link graph of maximum degree two. Groups conflict if their supports overlap or they are linked. A packing is a conflict-free family; a cover uses whole colour classes, links, and singleton groups, each at unit cost. A witnessed cycle uses a shared colour or the link for each consecutive pair, with consecutive witnesses distinct, including at closure. The certificate claims:

| Packing upper bound | Cover lower bound | Conclusion |
|---:|---:|---|
| 2 | 4 | Two disjoint witnessed triangles |
| 2 | 5 | Impossible |
| 3 | 5 | Two disjoint witnessed triangles, or a disjoint witnessed triangle and pentagon |

Groups in the family may be arbitrarily numerous. The observed maximum of ten groups in any certificate node is not a hypothesis or a cap on the family.

## Reproduction and exact-computation results

At the pinned commit, all entries in `SHA256SUMS` passed. In particular:

| File | SHA-256 |
|---|---|
| `Five.tex` | `aae8d902fc703f9811edb1232e250d19f9bf016972c2ce209d98d241cfd799dd` |
| `certificate/groups.cert.gz` | `a74cdc13cd4655896a7d210e3daabd8f3b98a79a24ff2ddea9155cac36bbc660` |
| `audit5/case5.bin.gz` | `8e5080fa22098141ff9f27285b0062c24c4332bbf2106fd5aa681842989b22b9` |
| `examples/host23.json` | `d9071edc363634515994a03c0b1e44e7bc8a843b87cf81da8466ee283df9fa5f` |

Reproduction command, from the cloned external repository:

```sh
cd five-exceptions
sha256sum -c SHA256SUMS
bash reproduce.sh > actual-replay.log
diff -u replay.log actual-replay.log
```

All three commands succeeded. The replay was byte-for-byte identical to `replay.log`; elapsed time was 7.760 seconds (user 7.036, system 0.234) on Python 3.12.3, GCC 13.3.0, and gzip 1.12. The upstream README reports GCC 14.2/Python 3.12.14 as its originating versions. No floating-point arithmetic or external solver is used.

Observed core outputs:

```text
PASS 8 trees, 912210 nodes
PASS 47577 nodes and end of file
Python proof regenerated identically.
Host and all 23 triangles verified.
Packing 10 and cover 12 verified.
Every pair of odd cycles meets. No single vertex hits all odd cycles.
```

The C++ certificate checker verifies all three table rows over eight roots and 912,210 proof-tree nodes; the C++ generator reproduced the exact checked-in bytes. The supplemental Python verifier checks the last row only, using two roots and 47,577 nodes. This is a finite proof of the group lemma under the encoded local rules, not an enumeration of all host graphs. The rest of the theorem relies on the manuscript's reductions and hand proofs.

## Independent reconstruction of the six-exception obstruction

I added [`audit_five_six.py`](audit_five_six.py), a separate standard-library checker. It reads only `examples/host23.json`; it does not import the external project's checker or use the listed triangle set. Run:

```sh
python3 -B audit_five_six.py /path/to/tuza-five/five-exceptions/examples/host23.json
python3 -B test_audit_five_six.py /path/to/tuza-five/five-exceptions/examples/host23.json
```

It independently:

* enumerates all host triangles from the 40 host edges and checks all 455 candidate vertex triples;
* exhaustively excludes `K4` and `W5` as subgraphs;
* constructs the 23-vertex triangle-interaction graph and verifies it is triangle-free with 29 edges;
* computes `nu` by exact maximum-independent-set recursion on the interaction graph;
* computes `tau` directly by dynamic programming over host edges as triangle-cover choices, without relying on the project's matching-cover identity;
* finds all simple odd cycles in the interaction graph and checks every pair of their label sets intersects;
* verifies the minimum exception-set size by counting constrained triangles and checking that the six repeated red edges attain the bound.

The checker does not assume the source's listed triangle order, interaction graph, packing/cover values, or claimed odd-cycle count. It derives triangles and conflicts from the colored host edges. The color partition and finite vertex labels are input witness data, checked for disjointness, uniqueness, and expected size. The covering optimum is computed directly from host-edge choices, rather than inferred from a matching theorem.

Adversarial tests exposed one input-validation weakness in the first version: converting edge arrays to sets silently collapsed duplicate entries. The checker now rejects duplicate red or blue entries before set conversion. Five malformed-input tests (duplicate red, duplicate blue, overlapping colors, deleted edge, deleted red witness) are rejected; the valid source still passes. These tests exercise parsing/consistency checks, not every possible corruption.

Observed output:

```text
PASS: host has 15 vertices, 40 edges, and exactly 23 triangles
PASS: no K4 or W5; interaction graph has 29 edges and is triangle-free
PASS: exact triangle packing nu=10, exact edge cover tau=12
PASS: six exceptions are necessary and sufficient for this host
PASS: 48 simple odd cycles (44 distinct vertex supports); every pair intersects
Exact DP states: independence=1663, cover=432
```

All calculations are exact finite enumeration or integer dynamic programming. In the graph, the interaction graph is `C23` plus six chords. The witness has 17 red and 23 blue host edges: every blue edge occurs twice, six red edges occur twice, and the other eleven red edges occur once. The six repeated red edges form `S`.

### Why six exceptions are minimal for this host

There are twelve selected triangles whose red edge is repeated. Each of those triangles has three multiplicity-two edges (its repeated red edge and its two blue edges), so condition (ii) forces every qualifying `S` to contain at least one edge of each of those twelve triangles. Every host edge belongs to at most two selected triangles; therefore five edges can meet at most ten of the twelve constrained triangles. At least six exceptions are necessary. The six repeated red edges meet all twelve, so six suffice. This is a counting proof, not a bounded search over candidate hosts.

### Why the labelled transfer fails

For this instance the exact optima are `nu=10`, `tau=12`. In a proposed root graph `P`, three incident root edges would have pairwise-conflicting labels, creating a triangle in the triangle-interaction graph. Since that graph is triangle-free, every such root has maximum degree at most two.

For a graph of maximum degree two, `b(P)-mu(P)` is exactly the number of odd-cycle components; paths and even cycles contribute zero. The required difference is `12-10=2`, so a transfer would require two vertex-disjoint odd cycles. Distinct root edges have distinct labels by injection, and adjacent root edges must label conflicting triangles, so those cycles would give vertex-disjoint simple odd cycles in the interaction graph. The independent enumeration found 48 simple odd cycles, representing 44 distinct vertex supports; all have length at least seven and every pair intersects. This rules out the transfer. It also verifies the paper's broader claim for any simple root with no triangles or pentagons, not just its proposed union-of-cycles form.

The first checker version stored cycles only as vertex sets and therefore coalesced four distinct cycle edge-sequences having repeated supports. This did not affect the pairwise-disjointness predicate, which is support-based, but it undercounted the displayed cycle total. The enumeration now stores oriented canonical cycle sequences and separately computes the number of distinct supports.

The example is **not** a counterexample to a packing-covering inequality: `3 tau = 36 <= 40 = 4 nu`, and `tau <= 2 nu`.

## Minimality and exhaustive-search scope

The exact results and the scope of each computation should not be conflated:

* **Five-versus-six exception threshold:** the six-edge lower bound for this particular host is established by the incidence count above. The universal positive five-exception direction is a theorem proof in `Five.tex`, not an exhaustive search over finite hosts.
* **Group lemma:** exhaustive proof-tree verification covers exactly the three rows in its table. Its completeness is argued by the manuscript's root and branching rules, and the verifier checks every prescribed child and end-of-file. It does not limit the total number of groups.
* **23-triangle example:** all host triangles and forbidden subgraphs are checked, and the packing, cover, and root obstruction are exactly verified. The source does **not** claim that 23 is the smallest possible witness, and no exhaustive search over smaller hosts is included.
* **Origin of the example:** the paper attributes it to an earlier private threshold audit. That audit's full generator, candidate search, and completeness argument are absent. Therefore the discovery process and any implied minimality in number of labels/host vertices remain **pending**.

## Proof review and trust boundary

I inspected the theorem, compression and lifting reductions, group lemma, sharpness argument, and both certificate verifiers. The six-exception host argument is supported by direct exact checks and a short independent deduction. The finite group lemma's checked proof tree appears to implement its stated induction: independent `(p+1)`-tuples branch on every admissible missing link; partial covers branch on every allowed unseen support; cycle leaves are checked with distinct consecutive witnesses. No concrete counterexample to those local rules was found.

The following proof obligations remain outside the finite certificate and are not independently machine-verified here:

1. translating a selected-triangle family to its interaction graph and identifying `nu` with independence and `tau` with clique cover under the `K4` exclusion;
2. the induced-pentagon consequence of the `K4`/`W5` host restrictions;
3. the path/cycle pruning, interval compression, packing/cover bounds, and cycle lifting;
4. the gap-one argument using the strong perfect graph theorem; and
5. the detailed split case for group packing one.

These are presented as hand proofs in the preprint. I reviewed their structure and found no definite logical gap, but this is not a line-by-line independent proof certification. The author explicitly reports no Lean certification or external referee report. There are no Lean sources or Lean tools (`lean`, `lake`, or `elan`) in this environment; no formalization was started.

For the six-exception direction, the implication from the computed facts to nonexistence of every allowed root is an elementary proof, not a finite enumeration of root graphs: triangle-freeness forces root maximum degree two; paths and even cycles have equal matching/cover numbers, while each odd cycle contributes one to `b-mu`; the required difference two forces two disjoint odd cycles, contradicted by the exact interaction-graph cycle check. This step introduces no extra hypotheses from the original proof.

## Literature and novelty

The two requested arXiv identifiers appear unrelated to Tuza's conjecture based on metadata found in public GitHub mirrors. Direct arXiv and metadata-service requests failed DNS resolution, so this identification is secondary-source metadata only:

| Identifier | Mirrored title/metadata | Audit assessment |
|---|---|---|
| [arXiv:2101.11269](https://arxiv.org/abs/2101.11269) | *On asymptotic fairness in voting with greedy sampling*; Abraham Gutierrez, Sebastian Müller, Stjepan Šebek; Probability and Game Theory ([metadata mirror](https://raw.githubusercontent.com/Lyken17/arXiv-stats/master/info/21-Jan/28/paper_info.json)). | No apparent bearing on triangle packing or labelled transfer. Full paper not retrieved. |
| [arXiv:2511.21524](https://arxiv.org/abs/2511.21524) | *k-path graphs: experiments and conjectures about algebraic connectivity and α-index*; Rafael L. de Paula, Claudia M. Justel, Carla S. Oliveira, Milena S. Carauba; Discrete Mathematics/Combinatorics ([metadata mirror](https://raw.githubusercontent.com/Lyken17/arXiv-stats/master/info/2025-November/27/paper_info.json)). | Graph-theoretic by subject, but no apparent relation to the stated Tuza transfer. Full paper not retrieved. |

The external project's `LITERATURE.md` compares its work with Sewell–Trotter (1993), Schrijver, the strong perfect graph theorem, Lakshmanan–Bujtás–Tuza (2016), Munaro (2018), and several recent rainbow-matching/triangle-packing preprints. It states that some results imply transfers only under extra exclusions and that no direct implication supplies this five-exception transfer. I have not independently retrieved the primary sources for those comparisons. Those comparisons, the claim of candidate novelty, and priority remain **pending**. The supplied arXiv identifiers do not substantiate prior work on this theorem.

A further relevant published result surfaced in the literature search: Chalermsook, Khuller, Sukprasert, and Uniyal, [*Multi-transversals for Triangles and the Tuza's Conjecture*](https://arxiv.org/abs/2001.00257v2), accepted at SODA 2020 (metadata from an [archived arXiv feed](https://raw.githubusercontent.com/HirokiHamaguchi/QiitaArticles/main/20261219_arXivTrend2026/data/cs-ds-2020/pages/2020-01-00000.xml) and a [secondary SODA index](https://raw.githubusercontent.com/swkim101/cspapers.org/main/index2/2020/soda/Multi-transversals%20for%20Triangles%20and%20the%20Tuza%27s%20Conjecture)). Its abstract states that for every `k >= 2` one can choose a multiset of at most `2k nu(G)` edges such that every triangle overlaps at least `k` chosen elements. This is related to Tuza packing/covering but does not, from the retrieved abstract, assert a labelled graph `P` preserving both exact optima and incidence. The full text and formal proceedings record were not reachable, so an implication/equivalence comparison remains pending.

The highest-priority unresolved citation is Jeurissen, *Covers, matching and odd cycles of a graph*, DOI `10.1016/0012-365X(75)90022-9`. Its title is close to the exact matching/cover/odd-cycle structure of this transfer theorem. The candidate project's `LITERATURE.md` says the prior publisher request returned 403 and makes no implication claim. Until the full paper and definitions/theorem are checked, it remains a material novelty risk. Sewell–Trotter's cited 1993 stability/circuit-cover result is another potentially close structural predecessor; its primary text was also unreachable in this environment.

## Result classifications

| Result | Classification | Reason |
|---|---|---|
| Source manuscript and certificate located at the pinned repository revision | **Verified** | Exact source commit and all manifest hashes recorded; no source modifications. |
| Three-row finite group lemma certificate | **Verified computationally** | C++ checker accepts 912,210 nodes; generator reproduces identical bytes; secondary Python check accepts 47,577 nodes for the `(3,5)` row. |
| Host is finite simple, K4-free, W5-free, and has exactly 23 selected triangles | **Verified** | Upstream checker and independent enumeration. |
| Obstruction optima `(nu,tau)=(10,12)` | **Verified** | Independent exact packing DP and direct edge-cover DP. |
| At least six exceptional edges are necessary for this host | **Verified** | Twelve constrained triangles, at most two per exceptional edge; six repeated red edges attain the bound. |
| No permitted triangle/pentagon-free root graph realizes both optima with the required label incidence | **Verified** | Triangle-free interaction graph forces root degree at most two; exact odd-cycle enumeration excludes two disjoint odd cycles. |
| Universal positive transfer theorem for at most five exceptions | **Pending** | Finite core verified, but hand reductions/cases are not independently formalized or Lean-checked. |
| 23 labels/15 host vertices are minimal among all obstructions | **Pending; not claimed in source** | No complete host search or prior private audit artifacts available. |
| Novelty/priority of the five-exception theorem | **Pending** | Primary literature comparison incomplete; source itself says candidate novelty and priority unconfirmed. |
| Multi-transversal SODA 2020 result as an equivalent labelled-transfer theorem | **Pending; no equivalence found from abstract** | It concerns multiset edge transversals, not the stated simultaneous exact matching/cover-preserving representation. Full paper unavailable. |
| First checker version's count of simple odd cycles | **Refuted and corrected** | It reported 44 by storing only vertex supports; the corrected canonical-cycle enumeration finds 48 cycles and 44 supports. The all-pairs-intersection conclusion is unchanged. |
| arXiv:2101.11269 or 2511.21524 as relevant prior Tuza results | **Refuted as apparent identification** | Mirrored metadata titles concern voting fairness and k-path algebraic connectivity, respectively; full text still inaccessible. |

## Reproduction environment and blockers

* Exact clone: `/tmp/tuza-five-audit`, commit `1b4b7bac2e507a44a8b22fa6158cdfa6281ef8e9`; clone remained clean.
* Local versions: Python 3.12.3, GCC 13.3.0, gzip 1.12.
* Full replay: 7.760 s elapsed; all checksums and expected-output comparison passed.
* PDF rebuild was not attempted because `pdflatex` is unavailable; the checked-in PDF checksum passed.
* `arxiv.org`, `export.arxiv.org`, OpenAlex, and Semantic Scholar could not be resolved. GitHub access worked, allowing secondary metadata lookups only.
* Lean is unavailable; no package installation was attempted.
* No changes were committed or pushed.
