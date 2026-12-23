"""Independent exact check of the linked 23-triangle six-exception example.

Run with the linked project's examples/host23.json as the sole input.
Uses only Python's standard library; all calculations are integer/set based.
"""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def edge(u, v):
    return tuple(sorted((u, v)))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def has_cycle_of_length_five(vertices, neighbors):
    for start in vertices:
        def extend(path):
            current = path[-1]
            if len(path) == 5:
                return start in neighbors[current]
            return any(
                w not in path and w in vertices and extend(path + [w])
                for w in neighbors[current]
            )

        if extend([start]):
            return True
    return False


def check(data):
    red_entries = [tuple(e) for e in data["red"]]
    blue_entries = [tuple(e) for e in data["blue"]]
    require(len(red_entries) == len(set(red_entries)),
            "duplicate red edge entry")
    require(len(blue_entries) == len(set(blue_entries)),
            "duplicate blue edge entry")
    red = set(red_entries)
    blue = set(blue_entries)
    host_edges = red | blue
    require(not red & blue, "red and blue edge sets overlap")
    require(all(len(e) == 2 and e[0] < e[1] for e in host_edges),
            "host edge encoding")
    vertices = sorted({v for e in host_edges for v in e})
    require(vertices == list(range(15)), "unexpected host vertex set")
    require((len(red), len(blue), len(host_edges)) == (17, 23, 40),
            "unexpected host edge counts")
    neighbors = {
        v: {w for w in vertices if w != v and edge(v, w) in host_edges}
        for v in vertices
    }

    require(
        not any(all(e in host_edges for e in combinations(q, 2))
                for q in combinations(vertices, 4)),
        "host contains K4",
    )
    require(
        not any(has_cycle_of_length_five(neighbors[hub], neighbors)
                for hub in vertices),
        "host contains W5",
    )

    triangles = [
        t for t in combinations(vertices, 3)
        if all(e in host_edges for e in combinations(t, 2))
    ]
    triangle_edges = [
        frozenset(combinations(t, 2))
        for t in triangles
    ]
    require(len(triangles) == 23, "triangle count")
    require(all(len(te & red) == 1 for te in triangle_edges),
            "not exactly one red edge per triangle")

    multiplicity = Counter(e for te in triangle_edges for e in te)
    require(set(multiplicity) == host_edges, "unused host edge")
    require(all(multiplicity[e] in (1, 2) for e in host_edges),
            "edge multiplicity outside {1,2}")
    require(
        Counter(multiplicity[e] for e in red) == {1: 11, 2: 6}
        and all(multiplicity[e] == 2 for e in blue),
        "red/blue multiplicities",
    )

    # The interaction graph has one vertex per selected triangle.
    interaction = [set() for _ in triangles]
    for i, j in combinations(range(len(triangles)), 2):
        if triangle_edges[i] & triangle_edges[j]:
            interaction[i].add(j)
            interaction[j].add(i)
    require(sum(map(len, interaction)) // 2 == 29,
            "interaction edge count")
    require(
        all(not (interaction[i] & interaction[j])
            for i in range(len(triangles)) for j in interaction[i]),
        "interaction graph contains a triangle",
    )

    neighbor_masks = [
        sum(1 << j for j in adj)
        for adj in interaction
    ]

    @lru_cache(None)
    def independence(mask):
        if not mask:
            return 0
        available = [i for i in range(len(triangles)) if mask >> i & 1]
        pivot = max(available,
                    key=lambda i: (neighbor_masks[i] & mask).bit_count())
        without = mask & ~(1 << pivot)
        return max(
            independence(without),
            1 + independence(without & ~neighbor_masks[pivot]),
        )

    # Direct minimum edge-cover DP over host edges, not the interaction graph.
    edge_cover_masks = []
    for host_edge in sorted(host_edges):
        covered = sum(
            1 << i for i, te in enumerate(triangle_edges)
            if host_edge in te
        )
        edge_cover_masks.append(covered)

    @lru_cache(None)
    def minimum_triangle_cover(mask):
        if not mask:
            return 0
        first = (mask & -mask).bit_length() - 1
        return 1 + min(
            minimum_triangle_cover(mask & ~covered)
            for covered in edge_cover_masks
            if covered >> first & 1
        )

    full = (1 << len(triangles)) - 1
    nu = independence(full)
    tau = minimum_triangle_cover(full)
    require((nu, tau) == (10, 12), "packing/cover optima")

    constrained = [
        i for i, te in enumerate(triangle_edges)
        if any(e in red and multiplicity[e] == 2 for e in te)
    ]
    require(len(constrained) == 12, "constrained-label count")
    require(
        all(sum(multiplicity[e] == 2 for e in triangle_edges[i]) == 3
            for i in constrained),
        "each constrained label must have three repeated edges",
    )
    exception_lower_bound = (len(constrained) + 1) // 2
    chosen_exceptions = {e for e in red if multiplicity[e] == 2}
    require(len(chosen_exceptions) == exception_lower_bound == 6,
            "six-edge exception minimum")
    require(all(any(e in triangle_edges[i] for e in chosen_exceptions)
                for i in constrained),
            "six chosen exceptions miss a constrained label")
    require(
        all(sum(e not in chosen_exceptions and multiplicity[e] == 2
                for e in te) <= 2 for te in triangle_edges),
        "exception set fails the per-triangle multiplicity condition",
    )

    # Enumerate every simple odd cycle once: its least label is the start,
    # and the orientation is canonicalized by its two start-neighbours.
    cycles = set()
    for start in range(len(triangles)):
        def extend(path, used):
            current = path[-1]
            for nxt in interaction[current]:
                if nxt == start:
                    if (len(path) >= 3 and len(path) % 2 == 1
                            and path[1] < path[-1]):
                        cycles.add(tuple(path))
                elif nxt > start and nxt not in used:
                    extend(path + [nxt], used | {nxt})

        extend([start], {start})

    require(cycles, "no odd cycles found")
    require(all(len(cycle) >= 7 for cycle in cycles),
            "triangle or pentagon in interaction graph")
    cycle_supports = [frozenset(cycle) for cycle in cycles]
    require(all(a & b for a, b in combinations(cycle_supports, 2)),
            "two vertex-disjoint odd cycles exist")
    support_count = len(set(cycle_supports))
    require((len(cycles), support_count) == (48, 44),
            "unexpected odd-cycle/support counts")

    print("PASS: host has 15 vertices, 40 edges, and exactly 23 triangles")
    print("PASS: no K4 or W5; interaction graph has 29 edges and is triangle-free")
    print(f"PASS: exact triangle packing nu={nu}, exact edge cover tau={tau}")
    print("PASS: six exceptions are necessary and sufficient for this host")
    print(
        f"PASS: {len(cycles)} simple odd cycles "
        f"({support_count} distinct vertex supports); every pair intersects"
    )
    print("Exact DP states:",
          f"independence={independence.cache_info().currsize},",
          f"cover={minimum_triangle_cover.cache_info().currsize}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("host_json", type=Path)
    args = parser.parse_args()
    check(json.loads(args.host_json.read_text(encoding="utf-8")))
