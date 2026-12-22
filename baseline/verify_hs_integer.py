"""Exact check for higman_sims_baseline.json, using the standard library.

The independent-set bound uses no optimizer. Given an independent set I,
take any x outside I. Put t = |I intersect N(x)|. Every y in I outside N(x)
defines a 6-subset N(x) intersect N(y) of the 22-t points in N(x) outside I.
Two different such sets meet in two points, by the independent-triple check.
The resulting incidence rows have Gram matrix 4 Id + 2 J. Its quadratic
form is 4 sum(a_i^2) + 2 (sum a_i)^2, positive for every nonzero vector.
The rows are independent. Thus |I| - t <= 22 - t. A neighborhood attains 22.

Coning translates matching edges to edge-disjoint triangles and a vertex
cover to covering spokes. Conversely a triangle transversal projects to
a base vertex cover by taking the base endpoint of each selected spoke
and either endpoint of every selected base edge.
"""
from itertools import combinations
import json
from pathlib import Path
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(data):
    raw = data["witt_blocks"]
    require(len(raw) == 77, "block count")
    points = set(range(22))
    triples = set(combinations(range(22), 3))
    blocks = []
    for b in raw:
        require(len(b) == len(set(b)) == 6 and set(b) <= points, "invalid block")
        for triple in combinations(sorted(b), 3):
            require(triple in triples, "repeated triple")
            triples.remove(triple)
        blocks.append(set(b))
    require(not triples, "uncovered triple")

    h = data["H"]
    expected = {(0, i + 1) for i in points}
    for i, block in enumerate(blocks):
        expected.update((p + 1, i + 23) for p in block)
        for j in range(i):
            if block.isdisjoint(blocks[j]):
                expected.add((j + 23, i + 23))
    edges = {tuple(e) for e in h["edge_list"]}
    require(edges == expected and len(h["edge_list"]) == len(edges) == 1100,
            "edge list differs from the Witt graph construction")
    require((h["vertices"], h["edges"], h["degree"]) == (100, 1100, 22),
            "inconsistent parameters")
    vertices = set(range(100))
    neighbors = [set() for _ in vertices]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    require(all(len(s) == 22 for s in neighbors), "degree")
    for u, v in combinations(range(100), 2):
        require(len(neighbors[u] & neighbors[v]) == (0 if (u, v) in edges else 6),
                "incorrect common-neighbor count")
    require(h["triangle_free"] is True, "triangle-free flag")

    # Every independent triple gives the same intersection in each of the
    # three possible choices of center x. One test per unordered triple suffices.
    checked = 0
    for x, y, z in combinations(range(100), 3):
        if y in neighbors[x] or z in neighbors[x] or z in neighbors[y]:
            continue
        require(len(neighbors[x] & neighbors[y] & neighbors[z]) == 2,
                "independent triple has other than two common neighbors")
        checked += 1
    # The Gram argument above now gives alpha <= 22.
    independent = set(h["independent_set"])
    require(len(h["independent_set"]) == len(independent) == 22
            and independent <= vertices
            and all(neighbors[v].isdisjoint(independent) for v in independent),
            "independent set")
    require(h["alpha_milp"] == 22, "stored alpha disagrees with integer proof")
    matching = [tuple(e) for e in h["perfect_matching"]]
    require(len(matching) == 50 and set(matching) <= edges
            and {v for e in matching for v in e} == vertices, "perfect matching")

    # The 100 spokes meet at the new apex. Each base edge creates a triangle
    # and the common-neighbor test excludes all other triangles.
    apex = 100
    cover = {(v, apex) for v in vertices - independent}
    require(len(cover) == 78 and all((u, apex) in cover or (v, apex) in cover
                                    for u, v in edges), "covering spokes")
    cone = data["cone"]
    require((cone["vertices"], cone["nu"], cone["tau"], cone["ratio"])
            == (101, 50, 78, "78/50"), "incorrect cone values")
    return checked


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name(
        "higman_sims_baseline.json")
    count = check(json.loads(path.read_text(encoding="utf-8")))
    print(f"PASS  Witt S(3,6,22), SRG(100,22,0,6), {count} independent triples, "
          "alpha=22, perfect matching=50, cone (nu,tau)=(50,78)")
