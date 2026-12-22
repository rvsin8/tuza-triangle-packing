# Tuza Triangle Packing

Tuza’s conjecture asks whether the minimum number of edges needed to meet every triangle is at most twice the maximum number of edge-disjoint triangles.

This repo starts with a runnable calibration example: a cone over the classical Higman–Sims graph. The checker reconstructs the base graph from a Witt design, checks the independent-set certificate and matching, and verifies packing 50 and cover 78 for the cone. This is a baseline, not a new theorem or a counterexample to Tuza’s conjecture.

```sh
cd baseline
python3 -B verify_hs_integer.py
```

Python standard library only. The unpublished working manuscripts and other study artifacts are not included. The separate [five-exception transfer paper](https://github.com/rvsin8/tuza-five) studies a different restriction.
