# Literature and Novelty Review

## Bottom line

The checked-out repository makes no novelty claim: its README calls the Higman–Sims cone a calibration baseline, explicitly says it is neither a new theorem nor a counterexample, and excludes unpublished manuscripts and other study artifacts. The baseline verifies one finite construction. It does not appear to state a new theorem, but this audit does not claim a comprehensive priority search for the classical construction.

The repository's link to `rvsin8/tuza-five` points to a separate project. Its publicly retrievable README and `LITERATURE.md` describe a research preprint titled *Five exceptional edges in triangle packing and covering*, dated 21 December 2026, call a simultaneous labelled transfer a **candidate novelty**, and say priority remains unconfirmed. Those are the authors' statements. The manuscript, finite certificates, proofs, and citations have not been independently audited as part of this checkout review. They should not be promoted to a discovery claim on this evidence.

## Requested papers and retrieval record

| Reference supplied for this audit | Result |
|---|---|
| [arXiv:2101.11269](https://arxiv.org/abs/2101.11269) | Direct `arxiv.org` access failed. Public GitHub metadata mirrors identify *On asymptotic fairness in voting with greedy sampling* (Gutierrez, Müller, Šebek), in probability/game theory; it appears unrelated to Tuza. Full paper and official metadata were not retrieved. |
| [arXiv:2511.21524](https://arxiv.org/abs/2511.21524) | Direct `arxiv.org` access failed. Public GitHub metadata mirrors identify *k-path graphs: experiments and conjectures about algebraic connectivity and α-index* (de Paula, Justel, Oliveira, Carauba), in discrete mathematics/combinatorics; it appears unrelated to this transfer. Full paper and official metadata were not retrieved. |

The failures to retrieve the papers are a hard limit, not evidence that no result is absent. The titles above came from public GitHub mirrors, not primary records. GitHub API access also allowed retrieval of the linked project's source, certificate, README, and literature comparison; the follow-up findings are in [`FIVE_SIX_AUDIT.md`](FIVE_SIX_AUDIT.md). Its cited sources and theorem descriptions were not checked against the cited publications here.

## What can and cannot be compared

* **Baseline in this repository:** the finite graph and cone give `(nu,tau)=(50,78)`. The construction is a checkable example, not a claimed strengthening of Tuza's conjecture. No bounded-packing theorem or equality classification is asserted.
* **Labelled transfer and exceptional-edge threshold:** neither is stated in this repository. No result from the linked project can be treated as a result of this checkout.
* **Published bounded-`nu` results and equality cases:** no source manuscript or citations for such claims are present in this checkout. The requested arXiv references were inaccessible, so a theorem-by-theorem comparison—including exact hypotheses, quantifiers, and theorem numbers—cannot responsibly be reported.
* **Candidate result in the linked project:** the linked literature file describes the transfer of a selected family to isolated edges and odd cycles under a five-exception hypothesis as candidate novelty. Its README reports a finite-certificate proof and examples, while explicitly disclaiming priority confirmation and external referee review. The finite certificate and six-exception example have now been reproduced; the overall hand proof and novelty still need independent review and primary-source comparison.

No statement here labels any result as genuinely novel, stronger than prior work, or first. The appropriate novelty classification for the present repository is **no novelty claim made**. For the linked transfer, novelty is **pending**.

## Work needed to complete the literature audit

1. Retrieve the two arXiv records and versions, then read the full papers rather than relying on search snippets.
2. Obtain primary sources for bounded triangle-packing results and equality classifications; compare definitions of packing, cover, host restrictions, and whether triangles are all triangles or a selected labelled family.
3. For each candidate transfer claim, compare the exact exceptional-edge and multiplicity assumptions, conclusion, and proof reduction against primary publications. Verify theorem numbers and dates directly.
4. Search alternate terminology and older literature, including relevant covering, matching, odd-cycle, and line-graph results. Record unsuccessful access separately from a negative search result.
5. Only then decide whether the five-exception threshold is equivalent to, implied by, or genuinely stronger than prior statements.
