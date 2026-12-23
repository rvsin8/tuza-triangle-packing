# Novelty and proof audit: the five-exception transfer theorem

23 December 2026. Audits `five-exceptions/Five.tex` in `rvsin8/tuza-five` (1b4b7ba). AI-assisted; **not** an independent
human review, and neither is the earlier [REFEREE_REPORT.md](REFEREE_REPORT.md).

**Superseded in part:** [PUBLICATION_REPORT.md](PUBLICATION_REPORT.md) now has the decision (REVISE). It shows that the case m(e) ≤ 2, and
the graph behind the threshold, come from classical α-critical graph theory, and it settles what the review of Jeurissen (1975) says.

## Verdict

- **Novelty: unresolved.** Nothing I could read implies the theorem. The closest title, Jeurissen (1975), could not be read.
- **Proof: all of Theorem 1, including that five is best possible, and Corollary 2 are now Lean theorems** (Section 5), proved
  from the hypotheses on the host graph with no further assumption.
- **Publication: not ready.** Jeurissen must be compared, and a human must check that the Lean statement says what the paper says.
- **Next action:** get Jeurissen's ten pages through a library and answer the three questions in Section 2.3.

## 1. The theorem

**Setting.** G is a finite simple graph with no K4 and no W5 subgraph (W5: a hub joined to a 5-cycle). F is a family of
distinct triangles of G, and m(e) counts the members of F containing edge e. ν is the largest number of pairwise
edge-disjoint members of F; τ is the fewest edges meeting every member.

**Theorem 1.** Suppose some set S of at most five edges satisfies

1. m(e) ≤ 2 for every edge e outside S, and
2. every triangle of F has at most two edges outside S with m(e) = 2.

Then there are a graph P, a disjoint union of isolated edges and odd cycles of length at least 7, and an injection from
E(P) to F, such that P has matching number ν and vertex cover number τ, |E(P)| ≤ |F|, and edges of P that meet have labels
sharing an edge of G. Five cannot be replaced by six, for any simple graph P without triangles or pentagons.

**Corollary 2.** 3τ ≤ 4ν, for F and all its subfamilies.

**Scope.** m is unbounded on S. The theorem says nothing about general graphs or Tuza's conjecture itself. At six exceptions
the *transfer* fails; the inequality 3τ ≤ 4ν is not shown to fail.

**Reformulation used below.** Let T be the graph on F joining triangles that share an edge. Then ν = α(T) (independence
number) and τ = θ(T) (clique cover number). By Lemma 3 the transfer follows from τ − ν vertex-disjoint odd cycles of T,
with consecutive shared edges distinct, whose costs (|C| − 1)/2 sum to at most ν.

## 2. Prior art

### 2.1 Sources read

"Proof read" means I read the proof in the source, not that I verified it in full.

| Source and statement | Hypotheses → conclusion | Relation to Theorem 1 |
|---|---|---|
| **Sewell–Trotter**, as Theorem 1 of [Fiorini–Joret, arXiv:0712.3956v2](https://arxiv.org/abs/0712.3956v2), p. 1; proof read, pp. 2–4 | Connected α-critical graph other than K1, K2, odd cycle → contains a totally odd K4-subdivision | No direct implication; gives the next row |
| **Min–max consequence**, same paper p. 1; also [Schrijver's manuscript](https://homepages.cwi.nl/~lex/files/badk4.pdf), p. 3 | No totally odd K4-subdivision as a subgraph → α equals the least cost of covering the vertices by vertices (1), edges (1) and odd cycles ((\|C\|−1)/2) | **Overlaps.** Gives the transfer whenever T satisfies this. See 2.2 |
| **Schrijver 2002**, main theorem: abstract, (2) and (6), pp. 1–2; Corollary 1a, p. 12; main proof read in part | No bad K4-subdivision → the same equality for all vertex weights | **Overlaps**, with the same limit |
| [**Munaro 2018**, author manuscript](https://pureadmin.qub.ac.uk/ws/portalfiles/portal/186487135/manuscript.pdf), Theorem 3, p. 4; proof read, pp. 13–14 | Each triangle shares at most two edges with others, m ≤ 4 → τ ≤ 3ν/2 | Independent: different class, weaker ratio, no transfer |
| Munaro, Theorem 4, p. 4; proof read, pp. 14–18 | No K4 or W5, T co-banner-free → τ ≤ 10ν/7 | Independent: T here may contain co-banners; 10/7 > 4/3 |
| Munaro, Theorems 2, 5, 9, pp. 3, 5, 12 | K4-free with T subcubic; P5-free; K4-free of maximum degree 4 → ratios 3/2, 3/2, 193/98 | Independent |
| Munaro, Theorem 13, p. 14; proof read | Subcubic, no triangle or pentagon → θ ≤ 10α/7 | Overlaps Corollary 2 when all m ≤ 2; weaker ratio there |
| Munaro, Conjecture 4, p. 18 | Same class → θ ≤ 4α/3 | **Overlaps.** If true, it implies Corollary 2 when all m ≤ 2. It is only a conjecture and gives no transfer |
| Munaro, Lemma 14, p. 14; proof read | For every ε, graphs without small wheels have τ > (2 − ε)ν | Consistent: shows some multiplicity limit is necessary for 4/3 |
| Haxell–Kostochka–Thomassé, only as Munaro's Theorem 1, p. 3 | K4-free, m ≤ 2 → τ ≤ 3ν/2 | Independent; original now read (Theorem 2 there) |
| [Lakshmanan–Bujtás–Tuza, arXiv:1410.8807v3](https://arxiv.org/abs/1410.8807v3), Theorem 13(c) | T has no induced C5 ⇔ G has no W5 or K5 | Used by the proof; cited correctly |
| Same, Theorem 18 | T(G) perfect → τ ≤ 2ν | Independent |
| [Vuong, arXiv:2612.12882v1](https://arxiv.org/abs/2612.12882v1), Theorem 1 | Every simple graph → 3τ ≤ 8ν | Independent; weaker constant, all triangles only |

**Added 23 December 2026.** Two recent Tuza papers, abstracts and main theorems only:
[arXiv:2608.06538](https://arxiv.org/abs/2608.06538) (maximum degree at most 7) and
[arXiv:2610.15539](https://arxiv.org/abs/2610.15539) (many edges) both prove τ ≤ 2ν under other hypotheses: independent. The
introduction of [arXiv:2205.10598](https://arxiv.org/abs/2205.10598) is on related *technique*: it studies covering graphs by
independent edges and odd cycles, and graphs with no two disjoint odd cycles, but only for graphs with a perfect matching and
without triangle families.

Nothing I read contradicts the theorem. Le–Pfender, Hommelsheim et al. and Stamoulis were compared in the earlier report;
none states a transfer.

### 2.2 How far the Sewell–Trotter overlap reaches

Section 8.1 of the paper correctly derives the transfer from the min–max theorem when T has no totally odd K4-subdivision.
Two facts limit that overlap; the first is not in the paper and should be added.

- **It never applies if some edge lies in four or more triangles of F.** Those four triangles form a K4 in T, and K4 itself
  is a totally odd (and bad) subdivision. So the older theorems can only cover families with m ≤ 3 everywhere, while the
  point of Theorem 1 is that m is unbounded on five edges.
- **It can fail even without triangles in T.** In the paper's 20-label example (a 20-cycle with two diameters), I recomputed
  α = 9 and θ = 10. Every odd cycle uses exactly one diameter, so has length 11 and any two meet; the cheapest cycle cover
  costs 10, not 9. The transfer still exists.

### 2.3 Jeurissen 1975: the open question

R. H. Jeurissen, *Covers, matching and odd cycles of a graph*, Discrete Math. 13 (1975) 251–260,
[doi:10.1016/0012-365X(75)90022-9](https://doi.org/10.1016/0012-365X(75)90022-9). **I have not read it** and assert nothing
about its theorems. It matters because, when T is triangle-free, τ − ν is exactly (vertex cover number of T) − (matching
number of T), and the title names those quantities together with odd cycles.

**What search summaries say (not a reading).** Several summaries of the abstract agree that the paper proves a generalisation of
König's equality for bipartite graphs, and *conjectures* an inequality between the matching number, the covering number and the
number of disjoint odd cycles. None gives the inequality. If that is right, the risk is a theorem or a later proof of the
conjecture, not only the 1975 paper. No later work citing the conjecture turned up in three searches, which proves nothing.

One limit is certain whatever the paper says. "Cover number − matching number ≤ number of vertex-disjoint odd cycles" is
false for all graphs: K5 gives 4 − 2 = 2 with one disjoint odd cycle, and the 23-label graph gives 13 − 11 = 2, also with one
and with no triangles. So any such theorem needs an extra hypothesis.

Questions to answer from the text:

1. Is there a theorem producing (cover − matching) vertex-disjoint odd cycles, and under what hypothesis?
2. Does that hypothesis hold for "paths and cycles plus at most five extra cliques"?
3. Does it bound the total cycle cost by the independence number, or treat clique covers instead of vertex covers?

### 2.4 Classification

| | Statement | Proof | Finite certificate | Lean |
|---|---|---|---|---|
| **Confirmed overlap** | Transfer when T has no totally odd K4-subdivision; ν = α(T), τ = θ(T); absence of pentagons | Cost of odd cycles; use of the strong perfect graph theorem | – | – |
| **Unresolved** | Triangle-free T (Jeurissen); Corollary 2 with all m ≤ 2 (Munaro's Conjecture 4, if since proved) | Compression into even and odd intervals: no source found, not specifically searched | – | – |
| **Possible novelty** | Transfer with unbounded m on five edges (the claim for "six fails" is withdrawn) | Group packing and resource covering, the two-lift split in Section 4 | Five-colour group lemma | Group lemma and obstruction |

"Possible" means only that no source I read contains it. The certificate and Lean work are specific to this project, but
that does not make the theorem new.

### 2.5 Primary sources not read

| Source | Reason |
|---|---|
| Jeurissen 1975 | ScienceDirect, the Nijmegen repository and CORE all return 403 to automated readers (tried again 23 December 2026) |
| Sewell–Trotter, JCTB 59 (1993) 74–84 | Same. Statement taken from Fiorini–Joret and Schrijver |
| Sewell–Trotter, Discrete Math. 147 (1995) 247–255 | Same |

Schrijver and Munaro were read as author manuscripts, not journal versions.

## 3. Audit of Sections 3 and 4

### 3.1 Attempts to break the lemmas

| Target | Method | Outcome |
|---|---|---|
| **Section 4**, whole claim: group packing 1 and cover ≥ 3 give two disjoint lifts costing at most 1 above baseline | `checks/split_check.cpp`: exhaustive growth of a counterexample over every chain structure and link placement; no bound on the number of groups assumed | **None exists.** 158,724 records, largest has 7 groups |
| Same, without the host-graph rules | `--no-host` | Counterexample found (ten single-mark triples), so those rules are essential and the search can fail |
| Section 2.1 pruning; Lemma 4 (`ν ≥ M + a`, `τ ≤ M + h + t`, `a ≤ t ≤ 5`); invalid-group cycles; lifting and cost formula (4) | `checks/section3_check.py`: 90,000 random abstract systems, everything recomputed from definitions | No failure; about 214,000 lifts checked |
| Same, with each bound of Lemma 4 or the cost formula tightened by one | Three mutated copies | All three rejected, as they should be |

These tests came before the Lean proof in Section 5. The Section 4 search takes the lifting rules and the reduction to groups
from Section 3 as given. The random tests use abstract systems with at most 19 labels, and only about 0.6% have gap two or more.

### 3.2 Risks, by severity

No critical or major defect was found.

| Severity | Item |
|---|---|
| **Medium (process)** | No human expert has checked the paper's Section 3. Its conclusion is now proved in Lean, but by a rearranged argument, so its wording still needs a reader |
| **Medium** | Section 4 fails without the two host facts (two edges lie together in at most one triangle; three edges cannot be paired on three different triangles). They appear mid-paragraph; make them a numbered lemma |
| **Medium** | Section 8.1 omits that Sewell–Trotter cannot apply once m ≥ 4 on some edge. This is the clearest separation from prior work |
| **Low** | Section 8.2 is a sketch: no running time. Label it a remark, or prove it |
| **Low** | Section 4.1 reuses G, the host graph, as the name of a group |
| **Low** | In Section 4.1, state that the witness between U and J differs from X because U avoids the colours of G |
| **Low** | Sharpness is stated for P "without triangles or pentagons", but the argument excludes every simple P |

### 3.3 Implicit assumptions, all of which hold

- Two labels are adjacent for one reason only, since distinct triangles share at most one edge.
- (Colours at a mark) + (ordinary neighbours) ≤ 3, since a triangle has three edges. This is why a linked end of a longer
  chain carries one colour.
- Contributions of pruned labels, unmarked cycles and all-even circuits add to both sides without interaction.
- Two lifts may use the same colour, because the criterion needs only vertex-disjoint cycles.
- Padding to five colour names adds no groups.

### 3.4 Citations

- Lakshmanan–Bujtás–Tuza, Theorem 13(c), and Schrijver, p. 3: correct.
- Sewell–Trotter: Schrijver credits the min–max form to the 1993 paper; Fiorini–Joret say it was noted in the 1995 paper.
  Cite both, plus Fiorini–Joret for a short accessible proof.
- Munaro: the descriptions in `LITERATURE.md` are correct.

## 4. What is checked, and how

| Component | Lean kernel | Program only | Hand only |
|---|---|---|---|
| Table 2 (all three rows, any number of groups) | ✔ | | |
| Lemma 5 for a = 1–4, without the strong perfect graph theorem | ✔ | | |
| 23-triangle example: host, ν = 10, τ = 12, no transfer to edges and odd cycles | ✔ | | |
| The 912,210-node certificate file | | ✔ two checkers | |
| Section 4, for groups as chains of marks (`split_lemma`) | ✔ | also exhaustive | also read |
| Pruning, compression, Lemma 4, lifting (`reduce`, `lemma4`, `transfer`) | ✔ | also random tests | also read |
| No short cycles; host facts; degree rule | ✔ | small cases | also read |
| **Theorem 1, positive part** (`five_exceptional_edges`); Corollary 2 (`ratio`) | ✔ | | also read |
| ν = α(T), τ = θ(T) (not needed in Lean) | | small cases | ✔ |
| Sharpness for every simple P | ✔ | | |

**Theorem 1 is formally verified, including the sentence on sharpness.**

## 5. The formal proof

`lean/FiveMain.lean` proves `five_exceptional_edges`: Theorem 1 without its last sentence, from the hypotheses in Section 1 above.
Nothing else is assumed. `ratio` is Corollary 2, including subfamilies. The kernel reports only `propext`, `Classical.choice` and
`Quot.sound`. Section 5.1 covers the last sentence.

| Paper | Lean | File |
|---|---|---|
| Degree rule; two edges on one triangle; three edges in pairs | `sys_ok`, `host2`, `host3` | `Host` |
| No triangle or pentagon with distinct names (Section 2) | `no_pentagon`, `seven` | `Pentagon`, `FiveMain` |
| Pruning; intervals shortened by two labels; marks joined into chains; invalid groups | `del_red`, `Sh.red`, `Fu.red`, `extract` | `Compress`, `Shorten`, `Fuse`, `FuseRed` |
| Whole compression | `reduce` | `FuseRed` |
| Lemma 4 | `lemma4` | `SectionThree` |
| Lifting and cost formula | `lift_cycle`, `Sol.gaps`, field `lift` of `Red` | `Terminal`, `Compress` |
| Section 4, "Hence t = 3" | `pack_one_cover` | `Terminal` |
| Sections 3 to 6 joined | `transfer` | `Terminal` |
| Matching and cover numbers of P | `matching_le`, `matching_ex`, `cover_ge`, `cover_ex` | `Root` |
| Lemma 3 and Theorem 1 | `five_exceptional_edges` | `FiveMain` |

**Where the Lean proof differs from the paper.** It proves the same theorem by a rearranged Section 3, so it does not certify
every sentence of the manuscript.

- Compression goes one step at a time. Each step carries its own label count, covering count and lift, and these add up to
  Lemma 4. The closed forms for an interval of length L are not stated separately. The baseline `M` in `lemma4` also counts
  pruned labels, which the paper removes first.
- Lemma 5 uses `gap_one`, not the strong perfect graph theorem.
- Pentagons are excluded by a direct proof from "no K4, no W5", not by citing Lakshmanan–Bujtás–Tuza.
- ν = α(T) and τ = θ(T) are not needed: packings and covers are compared with the host directly.

**Checks on the statement.** `wheel_transfer` applies the theorem to the seven-wheel with five spokes in S, where ν = 3 and τ = 4,
so the hypotheses can be met with a real gap. A corrupted `row14.json` and a corrupted case of `Pentagon.lean` were rejected.

### 5.1 Sharpness

`lean/Sharp.lean` proves the last sentence of Theorem 1, in the same graph model and with the same hypotheses. `HypN k` is the
hypothesis structure with "at most k exceptional edges"; the positive theorem uses `HypN 5`.

| Statement | Lean |
|---|---|
| The 23 triangles of Table 3 are exactly the triangles of a host without K4 or W5, and satisfy every hypothesis with six exceptions | `hyp23`, `F23_all`, `S6_ok` |
| ν = 10 and τ = 12, by the definitions of the positive theorem | `nu23`, `tau23` |
| No finite simple graph P, of any kind, transfers them | `no_simple_transfer` |
| "At most k exceptions" guarantees a transfer by some simple graph **if and only if k ≤ 5** | `five_is_best_possible` |
| Both parts of Theorem 1 together | `theorem_one` |
| The P of the positive part is a simple graph in this sense, with the same two optima | `Transfer.simple` |

The step that was by hand is now `MaxDeg2` and `odd_cycles_of_gap`. Three edges of P at one vertex would give three labels that
pairwise conflict, and there are none, so P has maximum degree two. Such a graph has at least b(P) − μ(P) = 2 vertex-disjoint
odd cycles. Their labels would form two disjoint odd cycles of conflicts, but any two of those share a label
(`odd_cycles_meet`).

**Tests.** `hyp22`, `near_miss`: without the first triangle five exceptions are enough and a transfer exists. `six_each`: none of
the six exceptions can be dropped. `wheel_simple`: the refuted property does hold for the seven-wheel. `sharp_mutations.sh`
corrupts an exception, a triangle, a cover and a colouring; Lean rejects each at the expected theorem. `sharp_check.py` reads the
data from the Lean files and recomputes everything with other algorithms: 48 odd cycles on 44 label sets, all meeting.

### 5.2 Line by line against the manuscript

| Five.tex, Theorem 1 and its setting | Lean | Difference |
|---|---|---|
| G finite simple | `Graph n` on 0, …, n−1 | None up to renaming vertices |
| No K4, no W5 *as a subgraph* | `K4Free`, `W5Free`, not "induced" | None |
| F a family of distinct triangles of G | `F.Nodup`, `IsTri` | Lists, vertices in increasing order; same objects |
| ν: most pairwise edge-disjoint members | `IsMax (Packing F)` | None |
| τ: fewest host edges meeting all members | `IsMin (Cover G F)` | None |
| S ⊆ E(G), at most five edges | a list of at most five vertex pairs | Lean does not ask that S lies in E(G) or has no repeats. This allows more, so the positive part is slightly stronger. The six edges of the example are distinct host edges |
| (1) m(e) ≤ 2 outside S | `two` | Over all pairs; m = 0 off the graph |
| (2) at most two edges outside S with m(e) = 2 | `most`, `ord` | None |
| P: disjoint isolated edges and odd cycles of length ≥ 7 | list `K` of sizes, each 1 or odd ≥ 7 | An explicit model; `Transfer.simple` turns it into a `Graph` with the same μ and b |
| Injection λ from E(P) to F | `label`, on the subtype of edges | None |
| μ(P) = ν, b(P) = τ | `IsMax (Matching K) ν`, `IsMin (VCover K) τ` | None |
| \|E(P)\| ≤ \|F\| | last clause of `Transfer` | None. Left out of `SimpleTransfer`, where it follows from injectivity |
| Edges of P that meet have labels sharing a host edge | `Meet`/`EMeet` → `Share` | None |
| "Five is best possible, even if one allows any simple P without triangles or pentagons" | `no_simple_transfer`, `five_is_best_possible` | Lean excludes **every** finite simple P, which is stronger |
| Corollary 2, with subfamilies | `ratio` | None |

One wording point in Section 7 of the paper: the "64 odd completions" are odd subgraphs with all degrees even. Only 48 are single
odd cycles. The argument is unaffected, since every odd cycle is among the 64.

## 6. Publication readiness

**Not ready.** Required, in order:

1. Compare Jeurissen's exact statements.
2. Independent human check of the Lean statement (`Host.lean`, `Root.lean`, `Transfer`, `SimpleTransfer`), then of the
   paper's Sections 3 and 4.
3. Add the m ≥ 4 separation, the 1995 citation and the numbered host lemma.
4. Rewrite the novelty claim to match the result of step 1.

**Single highest-value next action:** request Jeurissen's paper (ten pages) through a library, and answer the three questions
in Section 2.3. It is cheap, and it is the one known source that could change what the paper may claim.

## 7. Reproduce the new checks

```bash
g++ -O2 -std=c++17 -o split_check review/checks/split_check.cpp && ./split_check
```

```bash
python3 review/checks/section3_check.py 30000 1
```

Each takes under a minute. The run above used seeds 1, 2 and 3.
