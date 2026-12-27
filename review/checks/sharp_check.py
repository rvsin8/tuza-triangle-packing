"""Independent check of the finite data behind Sharp.lean. Usage: sharp_check.py Five.tex LEAN_DIR
Reads the data from the Lean sources themselves. Cycles are listed by path search (threshold.py uses
the cycle space instead), and the optima come from branching on triangles and edges."""
import re, sys
from functools import lru_cache
from itertools import combinations
sharp = open(sys.argv[2] + '/Sharp.lean').read(); obs = open(sys.argv[2] + '/Obstruction.lean').read()
def block(s, name): return re.search(r'def ' + name + r'\b[^\n]*:=\n?\s*\[(.*?)\]\n', s, re.S)[1]
def tups(b, k): return [tuple(map(int, m)) for m in re.findall(r'\(' + ','.join([r'\s*(\d+)\s*'] * k) + r'\)', b)]
F = tups(block(sharp, 'F23'), 3); S = tups(block(sharp, r'S6'), 2); rows = tups(block(obs, 'bipTable'), 2)
tex = open(sys.argv[1]).read(); tab = tex[tex.index(r'\label{tab:host}'):]; tab = tab[:tab.index(r'\bottomrule')]
paper = {int(i): (tuple(map(int, t.split(','))), tuple(map(int, r.split(',')))) for i, t, r in
         re.findall(r'(\d+) & (\d+,\d+,\d+) & (\d+,\d+)', tab)}
assert F == [paper[i][0] for i in range(23)] == tups(block(obs, 'tris'), 3)
print('PASS Lean triangles = Table 3, in order')

ed = lambda t: list(combinations(t, 2)); E = sorted({e for t in F for e in ed(t)}); V = range(15)
N = {v: {b for e in E for a, b in (e, e[::-1]) if a == v} for v in V}
assert [t for t in combinations(V, 3) if all(e in E for e in ed(t))] == sorted(F)
def closed_walk5(X):  # a closed walk of length five exists iff there is a triangle or a pentagon
    for s in X:
        R = {s}
        for _ in range(5): R = {y for x in R for y in N[x] & X}
        if s in R: return True
assert len(E) == 40 and not any(closed_walk5(N[v]) for v in V)
m = {e: sum(e in ed(t) for t in F) for e in E}
assert max(m.values()) == 2 and len(set(S)) == 6 and set(S) <= set(E)
assert all(sum(m[e] == 2 and e not in S for e in ed(t)) <= 2 for t in F)
reds = {paper[i][1] for i in range(23)}; assert set(S) == {e for e in reds if m[e] == 2}
two = [e for e in E if m[e] == 2]
assert not any(all(sum(m[e] == 2 and e not in Q for e in ed(t)) <= 2 for t in F) for Q in map(set, combinations(two, 5)))
print('PASS host hypotheses hold with the six exceptions; no five edges suffice')

A = [{j for j in range(23) if j != i and set(ed(F[i])) & set(ed(F[j]))} for i in range(23)]
assert not any(k in A[i] and k in A[j] for i in range(23) for j in A[i] for k in range(23))
@lru_cache(None)
def pack(left):
    if not left: return 0
    i = min(left); return max(pack(left - {i}), 1 + pack(left - {i} - A[i]))
@lru_cache(None)
def cover(left):
    if not left: return 0
    i = min(left); return 1 + min(cover(left - {j for j in left if e in ed(F[j])}) for e in ed(F[i]))
full = frozenset(range(23)); assert (pack(full), cover(full)) == (10, 12)
odd = []
def walk(s, path, used):
    for w in A[path[-1]]:
        if w == s and len(path) > 2 and path[1] < path[-1] and len(path) % 2: odd.append(frozenset(path))
        if w > s and w not in used: walk(s, path + [w], used | {w})
for s in range(23): walk(s, [s], {s})
assert len(odd) == 48 and len(set(odd)) == 44 and all(a & b for a, b in combinations(odd, 2))
print('PASS nu = 10, tau = 12, conflict graph triangle-free, 48 odd cycles, all pairs meet')
for r, c in rows:
    assert all((c >> v ^ c >> w) & 1 for v in range(23) for w in A[v] if not (r >> v | r >> w) & 1)
masks = [r for r, _ in rows]
assert all(any(all(c >> v & 1 for v in [x for x in range(23) if r >> x & 1]) for r in masks) for c in [sum(1 << v for v in o) for o in odd])
print(f'PASS {len(rows)} colouring rows are proper; every odd cycle contains a row')
