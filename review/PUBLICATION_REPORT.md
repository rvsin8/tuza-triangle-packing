# Referee report: publication decision

23 December 2026. Reviews commit `6c8d75a` here and `five-exceptions/Five.tex` in `rvsin8/tuza-five` (1b4b7ba).
Where this report differs from [NOVELTY_AND_PROOF_AUDIT.md](NOVELTY_AND_PROOF_AUDIT.md) or [REFEREE_REPORT.md](REFEREE_REPORT.md), it replaces them.

**Limit of independence.** The same AI assistant wrote the Lean proof and this report. The checks below were designed to be separate
from that proof, but they are not an independent human review.

## Recommendation: REVISE

| Question | Finding |
|---|---|
| **Formal correctness** | **Holds.** The Lean theorem states Theorem 1, slightly strengthened. No mathematical gap found |
| **Novelty when every m(e) ≤ 2** | **Largely classical.** The theorem follows in about a page from the theory of α-critical graphs (Section 3). The manuscript does not mention that theory |
| **Novelty of the threshold "five, not six"** | **The obstruction is a known graph in disguise.** The 23-label graph is a split form of one of the graphs in Surányi's 1975 classification |
| **Novelty when exceptional edges have m(e) ≥ 3** | **Open.** I found no result that implies it, and no reduction to the case above |
| **Publication readiness** | **Not yet.** The introduction, comparison section and claimed contribution must be rewritten around this |

Not STOP: the theorem is correct, and the case of unbounded multiplicity is not covered by anything I found. Not GO: a specialist
would recognise the missing connection, and the paper currently presents the threshold without it.

## 1. Formal correctness

I checked the statement separately from the proof.

- **Fresh restatement.** `checks/StatementCheck.lean` states the hypotheses again from the manuscript, with every project
  definition written out (no K4, no W5, m(e) as a count, "at most two edges" as "some edge fails"), and derives the conclusion. It compiles
  with only `propext`, `Classical.choice` and `Quot.sound`.
- **Definitions on small cases.** K4 is rejected by `K4Free` and the five-wheel by `W5Free`. An edge in three triangles has m = 3 and does
  not count towards condition (2). An exceptional edge does not count.
- **Separate replay.** `lean4checker` (v4.26.0) replayed `Terminal`, `Host`, `FiveMain`, `Obstruction`, `SimpleRoot` and `Sharp`
  through the kernel with no error. That covers these six modules, not the ones they import.
- **Hypotheses are not too strong.** The seven-wheel meets them with τ − ν = 1, and the 23-triangle host meets them with six exceptions.
- **Quantifiers.** For all G, F and S there exist P and λ. The optima ν and τ are proved to exist and are unique.

Differences from Theorem 1, none of which weakens it: S need not lie in E(G); "best possible" excludes every finite simple P, not only
those without triangles or pentagons; and F is a list without repeats. The full table is in Section 5.2 of the audit.

## 2. Jeurissen (1975)

I still have not read the paper. I have now read its review, [Zbl 0311.05129](https://zbmath.org/?q=an%3A0311.05129), which was
machine-transcribed from a scan. In the notation of that review, α is the *cover* number, β the matching number and γ the largest number of
**line-disjoint** (edge-disjoint) odd cycles:

- **Theorem, as reviewed.** G contains at least α(G) − β(G) "independent" odd cycles, generalising König's theorem.
- **Conjecture, as reviewed.** α(G) − β(G) ≤ γ(G).

The review does not define "independent". It cannot mean vertex-disjoint, because K5 has cover 4, matching 2 and no two vertex-disjoint odd
cycles. It is presumably weaker than edge-disjoint, since otherwise the conjecture would follow at once.

**Consequences.**

1. **It does not imply Theorem 1.** The theorem needs vertex-disjoint cycles of bounded total cost, for clique covers as well as edge covers.
   The reviewed theorem gives a weaker kind of independence, and the conjecture is unproved and, as reviewed, false.
2. **The conjecture as reviewed is false, and the paper's own example shows it.** The 23-label graph has cover 13, matching 11
   and maximum degree 3, so edge-disjoint cycles in it are vertex-disjoint. Any two of its odd cycles meet
   (`Obstruction.odd_cycles_meet`, kernel-checked). So the difference is 2 and γ = 1.
3. **A smaller counterexample has 15 vertices and 21 edges**: cover 9, matching 7, γ = 1. Its edges are
   0-3, 0-5, 0-7, 1-4, 1-6, 1-11, 2-7, 2-10, 2-11, 3-6, 3-13, 4-7, 4-8, 5-12, 5-13, 6-9, 8-9, 8-14, 9-10, 11-12, 13-14
   (`checks/critical_graphs.py`). I do not claim it is the smallest.

**Later work.** OpenAlex and Semantic Scholar list the same three citing works: Lewin (1981), Zaslavsky's signed-graph bibliography, and a 2026 paper on the
Begin-End Conjecture. I read none of the three. Two targeted searches found no proof, refutation or generalisation. Citation data for 1975 is
incomplete, so **I do not claim the refutation is new.** Before it is published, someone must read the exact conjecture in the original.
OpenAlex marks the [article](https://doi.org/10.1016/0012-365X(75)90022-9) as free to read, so a person can probably open it in a browser.

## 3. The case m(e) ≤ 2 follows from classical theory

Let T be the graph of conflicts between labels. When every m(e) ≤ 2, T has no triangle and maximum degree 3, so ν = α(T) is
the independence number and τ − ν = b(T) − μ(T), cover number minus matching number. This is the setting of Haxell, Kostochka and
Thomassé, *Packing and covering triangles in K4-free planar graphs*, Section 2 (Claims 4 and 5 there). Each edge of S now accounts for one edge
of T, so condition (2) says that deleting at most five edges leaves maximum degree 2.

A graph is **α-critical** if deleting any edge raises α. The **defect** of such a graph is |V| − 2α. Known results, as quoted in
[arXiv:0707.4085](https://arxiv.org/abs/0707.4085), Theorems 1.1 to 1.3:

- **Hajnal 1965:** connected graphs of defect 1 are the odd cycles.
- **Andrásfai 1967:** those of defect 2 are the odd subdivisions of K4.
- **Surányi 1975:** those of defect 3 come from K5 and three further graphs, with 7, 9 and 9 vertices. As quoted this says "odd subdivision", but
  vertices of degree 4 can also be split (replaced by a path of length two whose ends share the old edges), so the list is best read up to splitting.

**Proposition.** Let T be a finite graph with maximum degree at most 3 that has maximum degree at most 2 after deleting at most five edges. Then T has
b(T) − μ(T) vertex-disjoint odd cycles with Σ(|C| − 1)/2 ≤ α(T).

*Proof.*

1. Delete edges while α does not change, and drop isolated vertices. This gives α-critical components H with Σ b(H) = b(T), Σ α(H) ≤ α(T) and
   |E(H)| − |V(H)| ≤ 5.
2. Suppose a component other than K2 has a vertex v of degree 2 with neighbours x and y. If xy is an edge, the component is a triangle.
   Otherwise x and y have no other common neighbour: if w were one, take an independent set of size α + 1 in H − xw. It contains x and w, hence
   neither v nor y, and replacing x by v gives one of size α + 1 in H. So contracting v, x, y to one vertex keeps H α-critical and keeps the
   defect and |E| − |V|.
3. Repeating this ends at a triangle or at a graph of minimum degree at least 3. The latter has |V| ≤ 10, because
   |E| − |V| ≤ 5. Listing these 123 graphs leaves exactly K4 (defect 2) and three graphs of defect 3: K5, and those
   with 7 and 9 vertices and 11 and 14 edges.
4. H comes back from its core by splittings, which add one to μ each time. So b(H) − μ(H) is at most 1 for defects 1 and 2, and at most 2
   for defect 3. For defects 1 and 2, H has an odd cycle. For defect 3, every way of splitting the core down to degree 3 leaves two
   vertex-disjoint odd cycles; the check covers all 249 ways. For K5 this is visible by hand: the split at v pairs its four edges, and the
   two triangles through v using those pairs become disjoint.
5. Cost: with defect 1 the cycle costs α(H). With defect 2, |V| is even, so |C| ≤ |V| − 1 and the cost is at most (|V| − 2)/2 = α(H). With
   defect 3, |V| is odd, so two disjoint odd cycles cover at most |V| − 1 vertices and cost at most (|V| − 3)/2 = α(H). ∎

Since the host has no K4 or W5, these cycles have length at least seven, and Lemma 3 of the manuscript gives Theorem 1. No group lemma, certificate or
strong perfect graph theorem is needed.

**The threshold.** At six edges the same list has ten graphs. Exactly one admits a splitting without two disjoint odd cycles: the 9-vertex,
15-edge graph pictured third in Surányi's theorem. **The manuscript's 23-label graph reduces to that graph.** In the example every m(e) ≤ 2,
so sharpness lies entirely inside the classical case. What remains specific to the manuscript is realising the split graph by triangles in a host
without K4 or W5. It should be presented as that.

**Status of this section.** The proposition is a hand proof with a small finite check. It is not in Lean, and no one else has reviewed it. About 77,000 random
instances with five extra edges gave no failure. I read the classical theorems only as quoted in arXiv:0707.4085; my list for defect 3
agrees with the pictures there.

## 4. The case m(e) ≥ 3

With an exceptional edge in three or more triangles, T contains a clique and τ is a clique-cover number. Then b(T) − μ(T) is the
wrong quantity and Section 3 does not apply. I found no way to delete labels so as to reduce to it. This is where the manuscript's group
compression, finite lemma and split argument do work that I found nowhere else. "Found nowhere else" is a statement about my search only.

## 5. Comparison with the strongest known results

| Result | Implies Theorem 1? | Implies the threshold? |
|---|---|---|
| Andrásfai 1967, Surányi 1975, Hajnal 1965 with the finite check above | **Yes when all m(e) ≤ 2.** No otherwise | **Gives the obstruction graph** and shows five is enough; not the host |
| Lovász 1978, finite basis for each defect | No; explains why a finite list exists | No |
| Jeurissen 1975, theorem and conjecture as reviewed | No (Section 2) | No |
| Sewell–Trotter 1993; Schrijver 2002: α(T) equals the least cost of covering by vertices, edges and odd cycles when T has no totally odd (or bad) K4-subdivision | Only on that subclass. In the manuscript's 20-label example α = 9 but the least cost is 10, so no min–max theorem of this form can give the general case | No |
| Theorems on h-perfect graphs (cliques and odd cycles) | No, by the same 20-label example. I searched but did not read this literature closely | No |
| Haxell–Kostochka–Thomassé, *Graphs Combin.* 28 (2012), Theorem 2: K4-free and every edge in at most two triangles gives τ ≤ 3ν/2, with equality only for disjoint 5-wheels. **Now read**, author copy | No; weaker ratio, no transfer | No |
| Haxell–Kostochka–Thomassé, *European J. Combin.* 33 (2012), Theorem 1: stability near τ\* = 2ν | No | No |
| Munaro 2018, Theorems 3, 4, 13; Conjecture 4 | No | No |
| Vuong 2026, Theorem 1: 3τ ≤ 8ν for every graph | No | No |

**Does any single published theorem state Theorem 1 or its threshold?** None that I found. **Does known theory imply part of it?** Yes: the
whole case m(e) ≤ 2, and the graph behind the threshold.

## 6. Bibliography and claims

**Manuscript references.** All four entries match the publisher metadata (authors, title, volume, pages, year). Nothing to correct.

**To add to the manuscript**

- B. Andrásfai, On critical graphs, in *Theory of Graphs* (Internat. Sympos., Rome 1966), 1967, 9–19. Zbl 0182.58001.
- A. Hajnal, A theorem on k-saturated graphs, *Canad. J. Math.* 17 (1965), 720–724.
- L. Surányi, On line critical graphs, in *Infinite and Finite Sets* (Keszthely 1973), Colloq. Math. Soc. János Bolyai 10 (1975), 1411–1444. Zbl 0308.05126.
- L. Lovász, Some finite basis theorems on graph theory, in *Combinatorics* (Keszthely 1976), Colloq. Math. Soc. János Bolyai 18 (1978), 717–729. Zbl 0384.05022.
- R. H. Jeurissen, Covers, matching and odd cycles of a graph, *Discrete Math.* 13 (1975), 251–260. zbMATH prints "matchings"; the publisher's page prints "matching".
- P. Haxell, A. Kostochka, S. Thomassé, Packing and covering triangles in K4-free planar graphs, *Graphs Combin.* 28 (2012), no. 5, 653–662.
- A. Munaro, Triangle packings and transversals of some K4-free graphs, *Graphs Combin.* 34 (2018), no. 4, 647–668.
- E. C. Sewell, L. E. Trotter, Stability critical graphs and ranks facets of the stable set polytope, *Discrete Math.* 147 (1995), 247–255.

**Statements to change**

| Where | Now | Change to |
|---|---|---|
| `LITERATURE.md` heading and `five-exceptions/README.md` | "CANDIDATE NOVEL" for the whole transfer | Limit it to exceptional edges with m(e) ≥ 3, and say that the case m(e) ≤ 2 follows from α-critical graph theory |
| `LITERATURE.md`, 16 December draft (every multiplicity at most two) | Described as earlier project work | Say that its statement is covered by Section 3 |
| `Five.tex`, Section 7 | The example comes "from an earlier audit" | Name the third Surányi graph as its source |
| `Five.tex`, Section 8 | Compares only with Sewell–Trotter | Add α-critical graphs, Jeurissen and Haxell–Kostochka–Thomassé |
| `Five.tex`, "Verification and scope"; `README.md` | "no Lean certification" | Out of date: cite `theorem_one` and the commit |
| `NOVELTY_AND_PROOF_AUDIT.md`, Section 2.4 | "six fails" under possible novelty | Withdrawn; see Section 3 |
| `REFEREE_REPORT.md`, Section 7 | "A sharp threshold with an explicit 23-triangle obstruction" as a potential contribution | Reduced to the host realisation |

I have not edited `tuza-five`.

## 7. What a GO would need

1. **Rewrite the contribution** as: the classical case m(e) ≤ 2; the extension to unbounded multiplicity on five edges; a triangle realisation of
   the Surányi graph.
2. **Show the extension has content.** Give an example with some m(e) ≥ 3 where the conclusion is not a consequence of Section 3 applied to a
   subfamily, or prove that a reduction exists. If one exists, the main theorem becomes a corollary and this becomes STOP for the present paper.
3. **Read Jeurissen's article and Surányi's paper** in the original. If the conjecture is as reviewed, the counterexample is worth a remark.
4. **Have a specialist in stable sets or critical graphs** check Section 3 and the novelty of the m(e) ≥ 3 case.
5. **State the Lean theorem** by name and commit, and say where its proof differs from the text.

Step 2 decides the paper's value and should come first.

## 8. Reproduce

```bash
python3 review/checks/critical_graphs.py
```

Needs `networkx` and nauty's `geng`; takes about a second. The Lean statement check runs after the Lean build, from `review/lean`:

```bash
LEAN_PATH=. lean ../checks/StatementCheck.lean
```
