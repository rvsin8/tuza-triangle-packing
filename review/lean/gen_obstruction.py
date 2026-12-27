"""Emit the data part of Obstruction.lean (certificates only; Lean re-checks everything)."""
import sys, os
sys.argv = [sys.argv[0]] + sys.argv[1:]
from itertools import combinations
import json, re
tex = open(sys.argv[1]).read(); tab = tex[tex.index(r'\label{tab:host}'):]; tab = tab[:tab.index(r'\bottomrule')]
F = {int(i): tuple(map(int, t.split(','))) for i, t in re.findall(r'(\d+) & (\d+,\d+,\d+) &', tab)}
F = [F[i] for i in range(23)]; ed = lambda t: set(combinations(t, 2))
nb = [[j for j in range(23) if j != i and ed(F[i]) & ed(F[j])] for i in range(23)]
E = sorted(set().union(*map(ed, F)))
def pairs(av):
    """minimum cover of av by conflict pairs/singles (greedy exact by matching)"""
    vs = [v for v in range(23) if av >> v & 1]; mt = {}
    from functools import lru_cache
    @lru_cache(None)
    def f(m):
        if not m: return (0, ())
        v = m.bit_length() - 1; r = m ^ 1 << v; c, p = f(r); best = (c + 1, p + ((v, v),))
        for w in nb[v]:
            if r >> w & 1:
                c, p = f(r ^ 1 << w)
                if c + 1 < best[0]: best = (c + 1, p + ((v, w),))
        return best
    return f(av)
def tree(av, k):
    c, p = pairs(av)
    if c <= k: return '.pairs [' + ', '.join(f'({a},{b})' for a, b in p) + ']'
    best = None
    for v in range(23):
        if av >> v & 1 and k:
            o = av & ~(1 << v); i = o & ~sum(1 << w for w in nb[v])
            s = pairs(o)[0] - k + max(0, pairs(i)[0] - k + 1)
            if best is None or s < best[0]: best = (s, v, o, i)
    _, v, o, i = best
    return f'.br {v} ({tree(o, k)}) ({tree(i, k-1)})'
def oddsets():
    out = {}
    def rec(s, u, m, n):
        for w in nb[u]:
            if w == s and n >= 3 and n % 2: out[m] = 1
            elif w > s and not m >> w & 1: rec(s, w, m | 1 << w, n + 1)
    for s in range(23): rec(s, s, 1 << s, 1)
    return sorted(out)
def colour(m):
    c = {}
    for s in range(23):
        if m >> s & 1 or s in c: continue
        c[s] = 0; q = [s]
        while q:
            u = q.pop()
            for w in nb[u]:
                if m >> w & 1: continue
                if w not in c: c[w] = 1 - c[u]; q.append(w)
                else: assert c[w] != c[u]
    return sum(1 << v for v in c if c[v])
L = lambda x: '[' + ', '.join(map(str, x)) + ']'
print('def tris : List (Nat × Nat × Nat) :=\n  ' + L(f'({a},{b},{c})' for a, b, c in F))
print('/-- Conflict lists; `nb_correct` checks them against `tris`. -/\ndef nbs : List (List Nat) :=\n  ' + L(L(x) for x in nb))
print('/-- Host adjacency; `host_adj_correct` checks it against the edges of `tris`. -/\ndef hnbs : List (List Nat) :=\n  ' + L(L(sorted({w for e in E for w in e if v in e} - {v})) for v in range(15)))
print('def hostEdges : List (Nat × Nat) :=\n  ' + L(f'({a},{b})' for a, b in E))
print('def bipTable : List (Nat × Nat) :=\n  ' + L(f'({m},{colour(m)})' for m in oddsets()))
print('def alphaTree : BT :=\n  ' + tree(2**23 - 1, 10))
paths = 0
def cnt(u, m):
    global paths
    paths += 1
    for w in nb[u]:
        if not m >> w & 1: cnt(w, m | 1 << w)
for s in range(23): cnt(s, 1 << s)
print('rooted simple paths', paths, file=sys.stderr)
