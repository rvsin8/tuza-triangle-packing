# Tuza Triangle Packing

Tuza’s conjecture asks whether the minimum number of edges needed to meet every triangle is at most twice the maximum number of edge-disjoint triangles.

## Five exceptional edges

[Paper and finite certificates](https://github.com/rvsin8/tuza-five/blob/4aa3cadceb7673ecd73564f434d8c4937a1ebeaf/five-exceptions/README.md) · [Publication report](review/PUBLICATION_REPORT.md)

**Preprint under review.** [Independent feedback requested](https://github.com/rvsin8/tuza-five/issues/3) before submission. The existing audits are AI-assisted. Priority remains open.

The host is a finite simple graph with no K₄ or wheel on a five-vertex rim. Count multiplicities within the selected family of distinct triangles. Up to five exceptional host edges may have arbitrary multiplicity. Every other edge belongs to at most two selected triangles. Each selected triangle contains at most two nonexceptional edges of multiplicity exactly two.

Under these assumptions a labelled graph of isolated edges and odd cycles of length at least seven realizes both optima. Its matching number is the packing number ν and its vertex-cover number is the cover number τ. The edge labels are distinct selected triangles. Incident edges must label triangles that share a host edge. This gives **3τ ≤ 4ν** for every subfamily.

Six exceptional edges can prevent the transfer. The example has 23 triangles, ν = 10 and τ = 12. It still satisfies the inequality, 36 ≤ 40. The general Tuza conjecture remains open.

The [Lean 4.26.0 replay](https://github.com/rvsin8/tuza-triangle-packing/actions/runs/52398138837) checks the [combined theorem](https://github.com/rvsin8/tuza-triangle-packing/blob/559016a2f31bee7b1b3c1333e2cd8ae2767a987a/review/lean/Sharp.lean#L225-L251), four negative controls and a [separate restatement](https://github.com/rvsin8/tuza-triangle-packing/blob/559016a2f31bee7b1b3c1333e2cd8ae2767a987a/review/checks/StatementCheck.lean). The formal proof uses its own finite verification. The dated PDF and its certificate programs retain their original scope.

The [paper audit](https://github.com/rvsin8/tuza-five/blob/4aa3cadceb7673ecd73564f434d8c4937a1ebeaf/five-exceptions/referee-audit-2026-12-25/REFEREE_REPORT.md) and [companion publication report](https://github.com/rvsin8/tuza-triangle-packing/blob/559016a2f31bee7b1b3c1333e2cd8ae2767a987a/review/PUBLICATION_REPORT.md) recommend revision. The obstruction has a classical T₉ core. A priority check must address the exact host realization and the extension to exceptional multiplicity greater than two separately.

Run from the repository root with Lean 4.26.0 on PATH and Python 3 available.

```sh
cd review/lean
bash build.sh
LEAN_PATH=. lean ../checks/StatementCheck.lean
```

## Higman–Sims calibration

The separate baseline checks a cone over the classical Higman–Sims graph. The checker reconstructs the base graph from a Witt design, checks the independent-set certificate and matching, and verifies packing 50 and cover 78 for the cone. It uses only the Python standard library. Run from the repository root.

```sh
cd baseline
python3 -B verify_hs_integer.py
```
