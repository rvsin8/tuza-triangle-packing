# Tuza triangle packing · formal proof archive

Tuza’s general conjecture asks whether the smallest set of edges meeting every triangle has size at most twice the maximum number of edge-disjoint triangles. It remains open.

## Restricted five-exception theorem

For a finite simple host with no K₄ or wheel on a five-vertex rim, choose distinct triangles. Up to five host edges can have arbitrary multiplicity within that family; all others belong to at most two selected triangles. Each selected triangle has at most two ordinary edges of multiplicity two.

A labelled graph consisting of isolated edges and odd cycles of length ≥7 realizes both optima: matching number ν and vertex-cover number τ. Labels are distinct selected triangles; incident edges label triangles sharing a host edge. Therefore **3τ ≤ 4ν** on every subfamily.

![Selected direct Lean imports from Pentagon and Root through FiveMain to Sharp, with separate six-exception obstruction](review/visuals/theorem-one-imports.svg)

Six exceptions suffice to defeat any simple labelled transfer: the example has 23 triangles, ν = 10, τ = 12, and still satisfies 36 ≤ 40. The diagram shows selected direct imports, not every transitive dependency.

[Paper and sharpness figure](https://github.com/rvsin8/tuza-five/blob/main/README.md) · [Finite certificates](https://github.com/rvsin8/tuza-five/blob/4aa3cadceb7673ecd73564f434d8c4937a1ebeaf/five-exceptions/README.md) · [Combined theorem](https://github.com/rvsin8/tuza-triangle-packing/blob/559016a2f31bee7b1b3c1333e2cd8ae2767a987a/review/lean/Sharp.lean#L225-L251) · [Lean replay](https://github.com/rvsin8/tuza-triangle-packing/actions/runs/52398138837).

## Reproduce

Lean 4.26.0 (no Mathlib) and Python 3. From the repository root:

```sh
cd review/lean
bash build.sh
LEAN_PATH=. lean ../checks/StatementCheck.lean
```

For the full companion-paper audit, including separate proof checkers and mutations, see [review guide](review/README.md); the [statement check](review/checks/StatementCheck.lean) independently restates the theorem.

## Separate Higman–Sims calibration

The standard-library checker reconstructs the classical graph from a Witt design and verifies an exact independent-set bound, perfect matching, and cone packing 50 / cover 78.

```sh
cd baseline
python3 -B verify_hs_integer.py
```

## Status

[Publication report](review/PUBLICATION_REPORT.md) · [Novelty and proof audit](review/NOVELTY_AND_PROOF_AUDIT.md) · [Dated paper audit](https://github.com/rvsin8/tuza-five/blob/4aa3cadceb7673ecd73564f434d8c4937a1ebeaf/five-exceptions/referee-audit-2026-12-25/REFEREE_REPORT.md). Formal verification covers the original restricted theorem and six-edge sharpness; later companion-paper extensions are not included. The obstruction has a classical T₉ core. AI-assisted audits are not independent human peer review; [specialist feedback and priority](https://github.com/rvsin8/tuza-five/issues/3) remain open.
