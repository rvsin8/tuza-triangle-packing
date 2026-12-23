# Review artifacts

Start with [PUBLICATION_REPORT.md](PUBLICATION_REPORT.md) (the current decision), then [NOVELTY_AND_PROOF_AUDIT.md](NOVELTY_AND_PROOF_AUDIT.md) and [REFEREE_REPORT.md](REFEREE_REPORT.md). To reproduce everything:

```bash
TUZA_FIVE=/path/to/tuza-five LEAN=/path/to/lean bash review/run_all.sh
```

| Path | Purpose |
|---|---|
| `checks/check_trace.py` | Separate checker for the 912,210-node certificate |
| `checks/group_prover.py` | Separate proof search; writes `lean/dag/*.json` |
| `checks/threshold.py` | Five-versus-six checks and local host lemmas |
| `checks/falsify.cpp` | Randomised counterexample search with a known-failure control |
| `checks/split_check.cpp` | Exhaustive check of Section 4 of the paper |
| `checks/split_prover.py` | Writes `lean/dag/split.json`, the proof file for Section 4 |
| `checks/pentagon_prover.py` | Writes `lean/Pentagon.lean` |
| `checks/section3_check.py` | Random tests of pruning, Lemma 4 and lifting |
| `lean/GroupLemma.lean` | Definitions and soundness of the proof rules |
| `lean/DagLoader.lean` | Untrusted loader; the kernel checks every node |
| `lean/RowsMain.lean`, `lean/RowsGap.lean` | Final group theorems |
| `lean/SplitLemma.lean`, `lean/SplitMain.lean` | Section 4 (split lemma): definitions, rules, theorem |
| `lean/SplitExample.lean` | A system meeting the split lemma's hypotheses |
| `lean/Compress.lean`, `Shorten.lean`, `Fuse.lean`, `FuseRed.lean`, `Terminal.lean` | Section 3: compression, Lemma 4, lifting, link to the group theorems |
| `lean/Host.lean`, `Pentagon.lean`, `Root.lean` | Host graph and hypotheses; short cycles; the graph P |
| `lean/FiveMain.lean` | **Theorem 1 (positive part) and its corollary** |
| `lean/SectionThree.lean` | Lemma 4 in the paper's terms; seven-wheel example |
| `lean/Obstruction.lean` | The six-exception example: finite data and its checks |
| `lean/SimpleRoot.lean` | Transfers by an arbitrary finite simple graph P |
| `lean/Sharp.lean` | **Five is best possible; Theorem 1 complete (`theorem_one`)** |
| `checks/sharp_check.py` | Separate check of the six-exception data, read from the Lean files |
| `checks/critical_graphs.py` | α-critical graphs: the case m(e) ≤ 2, the source of the threshold, Jeurissen's conjecture |
| `checks/StatementCheck.lean` | Fresh restatement of the theorem and tests of its definitions |
| `checks/sharp_mutations.sh` | Corrupted copies of the example that Lean must reject |

Lean 4.26.0, no Mathlib.
