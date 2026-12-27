# Proof and Verification Status

## Definitions and scope

All graph statements below concern finite simple graphs. For a graph `G`, let `nu(G)` be the maximum number of pairwise edge-disjoint triangles and let `tau(G)` be the minimum number of edges meeting every triangle. Let `alpha(H)` be the maximum independent-set size and `beta(H)` the minimum vertex-cover size.

The repository certifies one base graph `H` and its cone `G`; it contains no general theorem about Tuza's conjecture, bounded packing number, equality cases, labelled transfers, or thresholds.

## Claim-by-claim status

### 1. Witt design

**Statement.** The JSON contains 77 subsets of size six of a 22-point set such that every three-point subset is contained in exactly one listed block.

**Verification.** The checker checks each block's size and range, removes each of its 20 triples from the set of all `C(22,3)=1540` triples, rejects repetition, and finally requires that none remain. Since `77 * C(6,3)=1540`, the counts are consistent. All operations are exact.

**Classification:** Computationally verified for the checked-in data and checker; not Lean-verified.

### 2. Base graph parameters and triangle-freeness

**Statement.** The graph constructed from those blocks has 100 vertices, 1,100 edges, degree 22 at every vertex, and every vertex pair has zero common neighbors if adjacent and six if nonadjacent.

**Verification.** The checker reconstructs the expected incidence/disjointness edge set, compares it with the entire listed edge set, checks the stored parameters, computes all neighborhoods, and checks common-neighbor counts for every one of the `C(100,2)` pairs. In particular, adjacent pairs have no common neighbor, which proves triangle-freeness. The JSON boolean `triangle_free` is not the only basis for that conclusion.

**Classification:** Computationally verified for this finite graph; not Lean-verified.

### 3. Independence number

**Statement.** `alpha(H)=22`.

**Lower bound.** The checker validates a 22-vertex independent set. Also, each neighborhood in a triangle-free 22-regular graph is an independent set of size 22.

**Upper-bound argument.** Let `I` be any independent set, choose `x` outside `I`, and let `t=|I intersect N(x)|`. For each `y` in `I \\ N(x)`, form `R_y=N(x) intersect N(y)`. The verified strongly regular parameters give `|R_y|=6`. Since `I` is independent, `R_y` contains no vertex of `I`, so `R_y` lies in a set of size `22-t`. For distinct `y,z` used here, `x,y,z` form an independent triple. The checker exhaustively verifies that every such triple has exactly two common neighbors; hence `|R_y intersect R_z|=2`. The Gram matrix of the incidence vectors of these sets has diagonal 6 and off-diagonal 2, namely `4 I + 2 J`, which is positive definite. The vectors are linearly independent, so there are at most `22-t` of them. Their number is `|I|-t`, yielding `|I|<=22`. Such an `x` exists because `H` has edges and therefore no independent set can be all 100 vertices.

The exhaustive step checks 77,000 independent triples. The linear-algebra step is a mathematical argument in the source comment, not a theorem proved by the program's type system.

**Classification:** Computationally verified within the listed finite graph, with a valid mathematical deduction; not formally verified.

### 4. Matching number and vertex-cover number

**Statement.** `nu(H)=50` for matchings in `H`, and `beta(H)=78`.

**Verification.** The 50 listed edges are checked to belong to `H` and to cover all 100 vertices exactly once, so they form a perfect matching and are maximum. For any graph, `beta(H)=|V(H)|-alpha(H)`, because complements of vertex covers are exactly independent sets. Thus `beta(H)=100-22=78`.

**Classification:** Computationally verified certificate plus elementary mathematical identity; not Lean-verified.

### 5. Cone packing and covering

**Statement.** If `G` is formed by adding an apex adjacent to all 100 vertices of triangle-free `H`, then `nu(G)=50` and `tau(G)=78`.

**Reduction proof.** Every triangle in `G` is the apex together with the endpoints of one edge of `H`. Two such triangles are edge-disjoint exactly when their base edges are vertex-disjoint, so triangle packings in `G` and matchings in `H` have the same optimum. A vertex cover `C` in `H` gives a triangle cover in `G` by taking the apex spokes to `C`. Conversely, from any triangle cover, map each selected spoke to its base endpoint and each selected base edge to one of its endpoints. The mapped vertices cover every edge of `H`, and their number is no greater than the original number of selected edges. Therefore `tau(G)=beta(H)`.

The checker checks a 50-edge perfect matching and the 78 spokes outside its checked independent set; it checks the stored `(nu,tau)` tuple. The reduction above supplies the mathematical link between these witnesses and the optima.

**Classification:** Verified for the stated cone by exact certificate checks and the reduction proof; no formal verification.

### 6. Color witness and Tuza's inequality

The JSON describes base edges as red and apex spokes as blue, so each cone triangle has one red edge. This is an immediate coloring witness, not a coloring theorem, and the checker does not have a general coloring-verification routine.

For this cone, `tau/nu=78/50=39/25=1.56 <= 2`; the example is consistent with Tuza's conjecture. It establishes no result for arbitrary graphs.

## Formal verification and trust boundary

There are no `.lean` files, `lakefile`, `lean-toolchain`, or installed `lean`/`lake` commands in the checkout. Consequently, **no theorem is formally verified by Lean**. The Python checker uses exact integer/set operations and no floating-point arithmetic or solver. Its correctness and the small Gram-matrix argument remain outside a proof assistant. `alpha_milp: 22` is merely a field in the data and is not treated as proof.

The checker is itself the only executable verifier. It was run as shipped and subjected to four corruption tests, but no separately implemented checker was available. The data file has SHA-256 `216da55d326a03ecaa4eda81483a389f070a591561298bb9488e93aff4c35537`; this digest was calculated during the audit, not compared against a pre-existing expected digest.

## Claims not established

No search establishes any universal bound beyond this cone, no exact classification for small `nu`, no equality theorem, no labelled-transfer theorem, and no sharp threshold. There are no Lean axioms or `sorry` declarations to inspect because there is no Lean source.
