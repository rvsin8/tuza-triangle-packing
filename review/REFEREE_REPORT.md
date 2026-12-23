# Referee report: `tuza-triangle-packing` and the five-exception transfer theorem

Reviewed: `rvsin8/tuza-triangle-packing` (`main` 0e27fd9, `audit/independent-math-audit` a0cd516) and
`rvsin8/tuza-five` (1b4b7ba), 23 December 2026. This is an AI-assisted review, not a journal referee report.
Reproduce everything with `TUZA_FIVE=… LEAN=… bash review/run_all.sh`.

**Update, later the same day:** [NOVELTY_AND_PROOF_AUDIT.md](NOVELTY_AND_PROOF_AUDIT.md) supersedes Section 6 on the four older papers
and adds Lean proofs of §4 and then of **all of Theorem 1**, sharpness included, and its corollary (`lean/FiveMain.lean`, `lean/Sharp.lean`). Item 4 of
Section 1, the "Read" entries in Section 4 and item 1 of Section 5 below describe the state before that.

**Superseded in part:** [PUBLICATION_REPORT.md](PUBLICATION_REPORT.md) now has the decision (REVISE). It shows that the case m(e) ≤ 2, and
the graph behind the threshold, come from classical α-critical graph theory, and it settles what the review of Jeurissen (1975) says.

## 1. Summary

1. **The repository under review contains no theorem, manuscript or Lean code.** `main` has a README, one JSON file and one
   checker for a known example. The theorem, the 912,210-node certificate and the six-exception example are all in `tuza-five`.
2. **The certificate is correct.** The author's checker accepts it, a separately written checker accepts it with the same
   count for every tree. The lemma it proves is now a kernel-checked Lean theorem, using a different and much smaller proof;
   the 912,210-node file itself was checked by the two programs, not by Lean.
3. **The six-exception obstruction is correct**, and its finite content is kernel-checked in Lean.
4. **I found no gap or circular argument in the proof for five exceptions.** That is a line-by-line reading plus partial
   machine checking. The full theorem is **not** formally verified.
5. **Novelty is not established.** The two supplied arXiv papers are irrelevant. The closest older paper (Jeurissen 1975)
   could not be read.

**Recommendation: not ready for publication.** Section 7 lists what is missing.

## 2. Verified results

"Lean" means checked by the Lean 4.26.0 kernel using only `propext`, `Classical.choice` and `Quot.sound`: no `sorry`,
added axioms or `native_decide`.

| Result | Evidence |
|---|---|
| Table 2, row 1: packing ≤ 2, cover ≥ 4 ⇒ two disjoint witnessed triangles | Lean `table_row1` |
| Table 2, row 2: packing ≤ 2, cover ≥ 5 is impossible | Lean `table_row2` |
| Table 2, row 3: packing ≤ 3, cover ≥ 5 ⇒ two disjoint triangles, or a triangle and a disjoint pentagon | Lean `table_row3` |
| **New:** Lemma 5 for a = 1, 2, 3, 4, **without the strong perfect graph theorem** | Lean `gap_one` |
| The host has exactly 23 triangles, no K4 and no W5 | Lean `triangles_exact`, `host_K4_free`, `host_W5_free` |
| ν = 10 and τ = 12 for that host | Lean `nu_le`, `nu_ge`, `tau_ge`, `tau_le` |
| Six exceptions are necessary and sufficient for that host | Lean `six_necessary`, `six_sufficient` |
| Any two odd cycles of its conflict graph share a label | Lean `odd_cycles_meet` |
| No root made of isolated edges and odd cycles realises (10, 12) | Lean `no_transfer` |
| Higman–Sims cone has (ν, τ) = (50, 78) | Existing checker rerun; its hand argument reviewed. Known example, not Lean |

The group theorems place no bound on the number of groups; the family may even be infinite. In Lean, `Root.mu` and
`Root.b` are *defined* by the standard matching and cover values of an odd cycle and an isolated edge.

**From `no_transfer` to every simple root graph (hand proof).** The conflict graph is triangle-free, so three root edges at
one vertex are impossible and the root has maximum degree at most two. Paths and even cycles have equal matching and cover
numbers, and each odd cycle adds one to the difference. A difference of two needs two disjoint odd cycles.

## 3. Computational evidence

| Check | Result |
|---|---|
| Author's pipeline (`reproduce.sh`) | Output byte-identical to `replay.log`; all checksums match |
| 912,210 nodes, separate checker (`check_trace.py`) | Accepted. Per tree: 1, 25, 1,109, 7,326, 6,532, 2,062, 403, 894,752 |
| 60 random corruptions of the certificate | All rejected |
| Separate proof search (`group_prover.py`) | Rows close in 5,301, 30 and 1,343 nodes after merging symmetric states |
| Threshold (`threshold.py`) | 48 odd cycles, shortest 9, all pairs meet; none of the 658,008 five-edge sets is admissible |
| Deleting any one of the 12 constrained labels (five exceptions remain) | A transfer exists in all 12 cases |
| Local lemmas on at most 7 vertices | Exhaustive: the clique lemma holds, and all 936 five-cycles with distinct consecutive names force K4 or W5 |
| Random search for a five-colour counterexample (`falsify.cpp`) | None found |

**How strong is the random search?** Moderate at best. The first, general sampler found no failures even at six colours,
where failures exist, so its silence says little. A sampler aimed at circuits with chords found 6 failures in 7,549
six-colour instances with gap at least two, and none in 2,174 such five-colour instances. At the six-colour rate one would
expect only about 1.7. Instances are abstract conflict systems, not necessarily realised by host graphs.

## 4. The five-exception proof, step by step

"Read" means I checked the argument by hand and found it valid.

| Step in `Five.tex` | Status |
|---|---|
| ν = α(T), τ = θ(T) under K4-freeness | Read; clique lemma also exhaustively checked |
| No short cycles (cites Lakshmanan–Bujtás–Tuza, Thm 13(c)) | Citation confirmed in the source; also checked exhaustively |
| Lemma 3, cycle criterion | Read |
| §2.1 pruning, §3.1 compression, Lemma 4 bounds | Read, including length-one links and single-mark circuits |
| §3.2 lifting and its cost formula | Read |
| Lemma 5, gap one | Read; group statement now in Lean without the cited theorem |
| §4, group packing one (all cases, Table 1) | Read. Now in Lean at the level of groups (`split_lemma`) |
| Lemma 6 and the certificate's reduction rules | Lean |
| Final assembly and Corollary 2 | Read |

**Circularity.** None found. "At most ten groups" is an outcome of the search and is never assumed. The certificate's writer
and checker share an author, so their agreement alone was weak evidence; the checks above remove that concern.

## 5. Unproved or unsupported claims

1. **(Resolved, see the update above.)** At the time of this report the positive theorem had no formal proof. Missing in Lean: the interaction-graph reduction, pruning and compression,
   Lemma 4, lifting, all of §4, and the assembly.
2. **(Resolved, see the update above.)** **Sharpness for arbitrary root graphs** uses the short hand step in Section 2.
3. **Minimality of the 23-label example** is unproved. The paper does not claim it.
4. **§8.2 (polynomial-time construction)** is a sketch: no running time, no implementation.
5. **Private sources.** The earlier "one-red theorem", the two-fold multiplicity draft and the search that found the
   23-label example are cited but not public, so I could not assess them.
6. **A dangling reference.** `tuza-five` calls this repository its "small-packing project", but no small-packing result is here.
   A correction is on the `tuza-five` branch `fix/companion-repository-link`.
7. **Statements on the earlier audit branch that no longer hold.** It says nothing was committed, and that the arXiv papers
   were unavailable.

## 6. Literature and novelty

arXiv papers were read as PDFs from arXiv's public Google Cloud bucket, since arxiv.org was blocked here.

| Source | Finding |
|---|---|
| arXiv:2101.11269 | Title, abstract and a text search read: *On asymptotic fairness in voting with greedy sampling*. **Unrelated**; the identifier is probably wrong |
| arXiv:2511.21524 | Title, abstract and a text search read: *k-path graphs: … algebraic connectivity and α-index*. **Unrelated**; the identifier is probably wrong |
| `rvsin8/tuza-five` | Source of every substantive claim. This repository adds nothing beyond it |
| Lakshmanan–Bujtás–Tuza, Thm 13(c); Le–Pfender (two results); Hommelsheim et al., Lemma 10; Stamoulis, Thm 5; Vuong, Thm 1 | Statements match the descriptions in `LITERATURE.md`; none states this transfer |
| **Jeurissen 1975**, *Covers, matching and odd cycles of a graph* | **Not read.** A search summary says it relates covering number, matching number and disjoint odd cycles. Highest novelty risk |
| Schrijver 2002, Munaro 2018 | Since read as author manuscripts; the manuscript's comparisons are correct |
| Sewell–Trotter 1993 | Original not read. Statement confirmed through Schrijver and Fiorini–Joret (arXiv:0712.3956) |

I found no direct conflict, but that is not evidence of priority. If the two arXiv numbers were meant to be Tuza papers, the
intended comparison has not been done; please send the right identifiers.

## 7. Potential contributions and required work

**Potential contributions, if novelty holds**
- The exact labelled transfer with up to five exceptional edges, giving 3τ ≤ 4ν on this restricted class.
- A sharp threshold with an explicit 23-triangle obstruction.
- From this review: a kernel-checked group lemma, a certificate far smaller than 912,210 nodes, and a route that avoids the
  strong perfect graph theorem.

The scope is narrow: K4- and W5-free hosts, with strong multiplicity limits. Nothing here bears on Tuza's conjecture in general.

**Required before submission**
1. Read Jeurissen and compare exact statements.
2. Have a human combinatorialist check §3 and §4, or formalise them.
3. Correct the two arXiv identifiers and compare with the intended papers.
4. Publish or remove the references to private drafts.
5. Put the theorem and its evidence in one repository, or state plainly that this one is only a baseline.

**Suggested improvements**
- Drop "without triangles or pentagons" from the sharpness statement. The argument excludes *every* simple root graph.
- Replace the strong perfect graph citation in Lemma 5 with the finite certificate.
- Expand §8.2 or cut it.
