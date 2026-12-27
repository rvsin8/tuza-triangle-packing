# Prioritized Research Roadmap

## Five strongest next directions

These are priorities for work that could be justified by the available evidence, not claims that the directions are novel.

1. **Complete primary-source literature comparison.** Retrieve the supplied arXiv papers and sources on bounded packing, equality cases, and labelled transfer. Record exact theorem statements, assumptions, dates, and theorem numbers. This is the prerequisite for any novelty assessment.
2. **Independently reproduce the linked five-exception certificate.** The local README points to that separate project, whose own README describes a finite proof certificate and replay commands. Inspect its source, verify hashes, and replay in a clean temporary location before evaluating the transfer theorem. Treat it as an external candidate, not as an established result.
3. **Build an independent verifier for the Higman–Sims baseline.** Reconstruct the Witt design and graph in a separately written implementation, verify matching and independence witnesses, and cross-check the `alpha=22` upper-bound argument. Add a checked-in expected digest only after choosing and documenting a provenance process.
4. **Formalize the small proof core.** Once a Lean toolchain is available, formalize the cone/matching and cone/vertex-cover reductions, the identity `beta=n-alpha`, and the positive-definite Gram-matrix lemma. A faithful finite verification of the graph data would still require a stated data-import/trust strategy.
5. **Define a scoped bounded-`nu` or equality-case search.** First obtain precise candidate statements from the literature. Then enumerate a rigorously bounded class with a proof of search completeness; report exact arithmetic, machine limits, and independently checkable witnesses. Do not treat an empirical threshold as a theorem.

## Completed experiment: external certificate replay

The highest-value immediate mathematical-computational experiment was an independent replay of the linked five-exception transfer certificate, because it is the only nearby artifact that makes a potentially substantive labelled-transfer claim. It is **not part of the current repository**. The source was pinned at `1b4b7bac2e507a44a8b22fa6158cdfa6281ef8e9`, its SHA256 manifest passed, and the full replay matched the expected log.

**Hypothesis to test:** the externally published certificate and replay script, when checked from a clean copy using only their documented dependencies, validate every prescribed branch and reproduce their recorded output byte-for-byte.

**Falsification criteria:** any recorded hash mismatch; any verifier failure; a replay diff; undocumented network/solver dependency; or a certificate branch omitted by the verifier. None occurred in this run.

The 23-triangle counterexample was also independently recomputed with `audit_five_six.py`; malformed-input mutation checks are in `test_audit_five_six.py`. Details and exact output are in [`FIVE_SIX_AUDIT.md`](FIVE_SIX_AUDIT.md).

This validates the finite proof artifact and host counterexample, not by itself the entire general theorem or its novelty. The next priority is a primary-source comparison against the relevant cited literature and an independent line-by-line proof review. Official arXiv/API domains were DNS-inaccessible; the requested identifiers were found in secondary metadata mirrors and appear unrelated.

An additional related work was identified from an archived metadata feed: Chalermsook, Khuller, Sukprasert, and Uniyal, *Multi-transversals for Triangles and the Tuza's Conjecture* (SODA 2020; arXiv:2001.00257v2). Its abstract describes multi-edge transversals, not the exact labelled transfer. Retrieving and reading the full paper is now a concrete literature follow-up.

The most urgent novelty check is Jeurissen's 1975 *Covers, matching and odd cycles of a graph* (DOI `10.1016/0012-365X(75)90022-9`): the title directly overlaps the root graph's matching/cover/odd-cycle structure, but the source's previous publisher request returned 403. Obtain this paper before describing the transfer as novel.

## What would justify a paper

A paper claim would require (i) a precise theorem with complete assumptions and quantifiers, (ii) an independently checked proof, including the finite-certificate reduction and all code/data inputs, (iii) reproducible clean-room execution, (iv) primary-source comparison against prior results, and (v) an explicit account of what remains external to any formal verification. The current Higman–Sims baseline alone does not meet that bar for a new theorem.
