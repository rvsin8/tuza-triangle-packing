#!/usr/bin/env python3
"""Generate dag/split.json, the untrusted proof file for the split lemma (Section 4 of Five.tex).

A record is a list of group supports (5-bit masks) and a list of links. Rules match SplitLemma.lean:
  I  two groups with disjoint supports must be linked      D  ... but one of them has two links already
  C  a cover of cost two forces a new group                F  two forced links at one group (Section 4.1)
  S3 H2 H3  pairs of group-disjoint triangles force some groups to be single marks, which then
                  carry too many colours or links, or contradict the host graph.
Usage: split_prover.py OUT.json
"""
import json, sys
from collections import Counter
from itertools import combinations, permutations
PERMS = list(permutations(range(5)))
PM = [[sum(1 << p[c] for c in range(5) if m >> c & 1) for m in range(32)] for p in PERMS]
has = lambda m, c: m >> c & 1

def canon(S, E):
    """Canonical record, group order (new -> old) and colour map (old -> new)."""
    best = None
    for t, p in zip(PM, PERMS):
        it = sorted((t[m], i) for i, m in enumerate(S)); ix = {i: k for k, (_, i) in enumerate(it)}
        key = (tuple(m for m, _ in it), tuple(sorted(tuple(sorted((ix[a], ix[b]))) for a, b in E)))
        if best is None or key < best[0]: best = key, [i for _, i in it], p
    return best

def triangles(S, E):
    L = {tuple(sorted(e)) for e in E}; n = len(S); out = []
    W = {(i, j): [c for c in range(5) if has(S[i] & S[j], c)] + [5] * ((i, j) in L) for i, j in combinations(range(n), 2)}
    cod = lambda w, o: w if w < 5 else 5 + o
    for a, b, c in combinations(range(n), 3):
        for u in W[a, b]:
            for v in W[b, c]:
                for w in W[a, c]:
                    if any(x == y < 5 for x, y in ((u, v), (v, w), (w, u))): continue
                    out.append(((a, b, c, u, v, w), {a: (cod(w, c), cod(u, b)), b: (cod(u, a), cod(v, c)), c: (cod(v, b), cod(w, a))}))
    return out

def leaf(S, E):
    n = len(S); R = range(n)
    nb = [[b if a == i else a for a, b in E if i in (a, b)] for i in R]
    cols = [[c for c in range(5) if has(m, c)] for m in S]
    for g in R:
        if len(nb[g]) == 2 and not S[g] & (S[nb[g][0]] | S[nb[g][1]]):
            U, V = nb[g]; rest = [j for j in R if j not in (g, U, V)]
            for J, K in permutations(rest, 2):
                for X, Y in permutations(cols[g], 2):
                    if has(S[J], X) and has(S[K], Y): return ['F', g, U, V, J, K, X, Y]
    pairs = [(p, q) for p, q in combinations(triangles(S, E), 2) if not set(p[0][:3]) & set(q[0][:3])]
    full = [{} for _ in R]                       # contact pair -> index of a pair of lifts, or None
    for k, (p, q) in enumerate(pairs):
        for i in R:
            full[i].setdefault(tuple(sorted(p[1].get(i) or q[1].get(i) or ('any', 'any'))), k)
    def spans(i, x, y):
        f = full[i]
        if x >= 5 and y >= 5 and x != y: return []
        for key in ((min(x, y), max(x, y)), ('any', 'any')):
            if key in f: return [f[key]]
    single = {}
    for i in R:
        ks = cols[i] + [5 + j for j in nb[i]]
        if len(cols[i]) == 1: single[i] = [0, cols[i][0]], []; continue
        opts = [([1, *t], [spans(i, t[0], t[1]), spans(i, t[1], t[2]), spans(i, t[0], t[2])])
                for t in [(x, x, x) for x in ks] + list(combinations(ks, 3))]
        opts += [([2, l], [spans(i, c, 5 + l) for c in cols[i]]) for l in nb[i]]
        opts = [(len({k for x in s for k in x}), r, {k for x in s for k in x}) for r, s in opts if None not in s]
        if opts: _, r, used = min(opts, key=lambda o: o[:2]); single[i] = r, used
    found = []
    def add(kind, groups, tail):
        used = sorted(set().union(*(single[g][1] for g in groups)))
        found.append((len(used), [kind, [list(pairs[k][0][0] + pairs[k][1][0]) for k in used], *groups, *(single[g][0] for g in groups), *tail]))
    for i in single:
        c, l = cols[i], nb[i]
        if len(c) >= 3 and l: add('S3', [i], c[:3] + l[:1])
    for i, j in combinations(single, 2):
        s = [c for c in cols[i] if c in cols[j]]
        if len(s) >= 2: add('H2', [i, j], s[:2])
    for a, b, c in combinations(range(5), 3):
        q = lambda x, y: [i for i in single if has(S[i], x) and has(S[i], y)]
        for i in q(a, b):
            for j in q(b, c):
                for k in q(a, c):
                    if len({i, j, k}) == 3: add('H3', [i, j, k], [a, b, c])
    return min(found, key=lambda t: t[0])[1] if found else None

lines, index = [], {}
def prove(S, E):
    """Return the child reference [node, group order, colour map] for a record."""
    (T, F), order, p = canon(S, E)
    if (T, F) not in index:
        index[T, F] = None; n = len(T)
        node = leaf(T, F)
        if node is None:
            deg = Counter(x for e in F for x in e)
            need = [e for e in combinations(range(n), 2) if not T[e[0]] & T[e[1]] and e not in F]
            sat = [e for e in need if deg[e[0]] > 1 or deg[e[1]] > 1]
            if sat:
                i, j = sat[0]; node = ['D', i, j] if deg[i] > 1 else ['D', j, i]
            elif need: node = ['I', *need[0], prove(T, (need[0],) + F)]
            else:
                full = (1 << n) - 1
                res = [(sum(1 << i for i in range(n) if has(T[i], c)), 1 << c, ('c', c)) for c in range(5)]
                res += [(1 << a | 1 << b, 0, ('p', [a, b])) for a, b in F] + [(1 << i, 0, ('s', i)) for i in range(n)]
                ok = [(x, y) for x, y in combinations(res, 2) if x[0] | y[0] == full]
                assert ok, ('counterexample?', T, F)
                x, y = max(ok, key=lambda t: bin(t[0][1] | t[1][1]).count('1'))
                pick = lambda k: [v[2][1] for v in (x, y) if v[2][0] == k]
                paid = x[1] | y[1]
                node = ['C', pick('c'), pick('p'), pick('s'), [[m, prove(T + (m,), F)] for m in range(1, 32) if not m & paid]]
        index[T, F] = len(lines); lines.append(json.dumps([T, F, node], separators=(',', ':')))
    assert index[T, F] is not None, 'cycle'
    return [index[T, F], order, list(p)]
prove((), ())
open(sys.argv[1], 'w').write('\n'.join(lines) + '\n')
print('split: %d nodes' % len(lines), dict(Counter(json.loads(l)[2][0] for l in lines)), 'largest record', max(len(json.loads(l)[0]) for l in lines), 'groups')
