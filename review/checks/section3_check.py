#!/usr/bin/env python3
"""Random attack on the intermediate statements of Sections 2.1 and 3 of Five.tex.

Instances are abstract: ordinary paths/cycles plus at most five colour classes, with
(#colours)+(ordinary degree) <= 3 and at most one adjacency name per pair. They need not come from hosts.
Every quantity is recomputed from the definitions: alpha by branching, theta by exact set cover.
Checked: each pruning step lowers alpha and theta by exactly one; nu >= M+a; tau <= M+h+t; a <= t <= 5;
the cycle from each invalid group; and every lift of a witnessed triangle or pentagon (is it a simple odd
cycle of T, are consecutive names distinct, does its cost match the formula).
Usage: section3_check.py [instances] [seed]
"""
import random, sys
from functools import lru_cache
from itertools import combinations, product, permutations
from collections import Counter

def make(rng):
    comps, n = [], 0
    for _ in range(rng.randint(1, 3)):
        cyc = rng.random() < .4
        k = rng.randint(4, 11) if cyc else rng.randint(1, 9)
        if n + k > 19: break
        comps.append((cyc, list(range(n, n + k)))); n += k
    name = {}
    for cyc, c in comps:
        for i in range(len(c) - (not cyc)):
            u, v = c[i], c[(i + 1) % len(c)]; name[frozenset((u, v))] = ('o', u, v)
    deg = Counter(x for e in name for x in e); col = [set() for _ in range(n)]
    for c in range(rng.randint(1, 5)):
        cls = []
        for v in rng.sample(range(n), n):
            if len(cls) >= rng.randint(1, 5): break
            if deg[v] + len(col[v]) < 3 and all(frozenset((u, v)) not in name for u in cls):
                for u in cls: name[frozenset((u, v))] = c
                cls.append(v); col[v].add(c)
    return comps, col, name

def alpha(V, name):
    adj = {v: 0 for v in V}
    for e in name:
        u, v = e
        if u in adj and v in adj: adj[u] |= 1 << v; adj[v] |= 1 << u
    @lru_cache(None)
    def f(m):
        if not m: return 0
        v = max((i for i in V if m >> i & 1), key=lambda i: bin(adj[i] & m).count('1'))
        if not adj[v] & m: return bin(m).count('1')
        return max(f(m & ~(1 << v)), 1 + f(m & ~(1 << v) & ~adj[v]))
    return f(sum(1 << v for v in V))

def theta(V, name):
    res = {}
    for e, x in name.items():
        for v in e:
            if v in V: res[x] = res.get(x, 0) | 1 << v
    by = {v: [r for r in res.values() if r >> v & 1] or [1 << v] for v in V}
    @lru_cache(None)
    def f(m):
        if not m: return 0
        v = min((i for i in V if m >> i & 1), key=lambda i: len(by[i]))
        return 1 + min(f(m & ~r) for r in by[v])
    return f(sum(1 << v for v in V))

def is_cycle(c, name):
    k = len(c)
    if k % 2 == 0 or len(set(c)) != k: return False
    nm = [name.get(frozenset((c[i], c[(i + 1) % k]))) for i in range(k)]
    return None not in nm and all(nm[i] != nm[i - 1] for i in range(k))

def run(rng, st):
    comps, col, name = make(rng)
    V = {v for _, c in comps for v in c}
    al, th = alpha(V, name), theta(V, name)
    # pruning (Section 2.1); components become arcs
    parts = []
    for cyc, c in comps:
        if cyc: parts.append((True, c)); continue
        todo = c
        while todo:
            if not col[todo[-1]]: todo = todo[::-1]
            if col[todo[0]]: break
            V -= set(todo[:2]); todo = todo[2:]
            a2, t2 = alpha(V, name), theta(V, name)
            assert (a2, t2) == (al - 1, th - 1), 'pruning'
            al, th = a2, t2; st['prune'] += 1
        if todo: parts.append((False, todo))
    M = h = 0; groups, links = [], []        # a group is the list of all its labels in order
    for cyc, c in parts:
        mk = [i for i, v in enumerate(c) if col[v]]
        if not mk:                             # unmarked circuit: a component of T
            V -= set(c); al -= len(c) // 2; th -= (len(c) + 1) // 2; continue
        if cyc: c = c[mk[0]:] + c[:mk[0]] + [c[mk[0]]]; mk = [i - mk[0] for i in mk] + [len(c) - 1]
        iv = [c[i:j + 1] for i, j in zip(mk, mk[1:])]
        M += sum((len(x) - 1) // 2 for x in iv)
        odd = [k for k, x in enumerate(iv) if len(x) % 2 == 0]
        if cyc:
            if not odd: st['all-even circuit'] += 1; continue
            iv = iv[odd[0] + 1:] + iv[:odd[0] + 1]
            cur = [iv[0][0]]
        else: cur = [c[mk[0]]]
        first = len(groups); ends = []
        for x in iv:
            if len(x) % 2: cur += x[1:]
            else: groups.append(cur); ends.append((len(groups) - 1, x)); cur = [x[-1]]
        if not cyc: groups.append(cur)
        for g, x in ends:
            links.append((g, g + 1 if g + 1 < len(groups) else first, x))
    valid, invalid = [], []
    for g, c in enumerate(groups):
        cnt = Counter(x for v in c for x in col[v]); self_ = [x for a, b, x in links if a == b == g]
        if self_ or max(cnt.values()) > 1:
            invalid.append(g)
            if self_: cy = c + self_[0][1:-1]
            else:
                q = [i for i, v in enumerate(c) for x in col[v] if cnt[x] > 1]
                i, j = min(((i, j) for i, j in combinations(q, 2) if col[c[i]] & col[c[j]]), key=lambda t: t[1] - t[0])
                cy = c[i:j + 1]
            assert len(set(cy)) == len(cy) and len(cy) % 2, 'invalid cycle'
            if len(cy) > 3: assert is_cycle(cy, name), 'invalid cycle'
            st['invalid group'] += 1
        else: valid.append(g)
    h = len(invalid); sup = {g: set().union(*(col[v] for v in groups[g])) for g in valid}
    L = [(a, b, x) for a, b, x in links if a in sup and b in sup and a != b]
    joined = {frozenset((a, b)) for a, b, _ in L}
    conf = lambda p, q: bool(sup[p] & sup[q]) or frozenset((p, q)) in joined
    a = max(k for k in range(len(valid) + 1) if any(all(not conf(p, q) for p, q in combinations(s, 2)) for s in combinations(valid, k))) if len(valid) < 13 else None
    if a is None: return
    R = [{g for g in valid if c in sup[g]} for c in range(5)] + [set(j) for j in joined] + [{g} for g in valid]
    t = next(k for k in range(6) if any(set().union(*s) >= set(valid) for s in combinations(R, k)))
    assert a <= t <= 5 and al >= M + a and th <= M + h + t, 'Lemma 4'
    st['Lemma 4'] += 1; st['gap>=2'] += th - al >= 2
    # lifting (Section 3.2)
    wit = {}
    def add(p, q, w, u, v, path): wit.setdefault((p, q), []).append((w, u, v, path)); wit.setdefault((q, p), []).append((w, v, u, path[::-1]))
    at = {(g, x): v for g in valid for v in groups[g] for x in col[v]}
    for p, q in combinations(valid, 2):
        for x in sup[p] & sup[q]: add(p, q, x, at[p, x], at[q, x], [])
    for i, (p, q, x) in enumerate(L): add(p, q, ('l', i), x[0], x[-1], x[1:-1])
    done = 0
    for k in (3, 5):
        for s in combinations(valid, k):
            for r in permutations(s[1:]):
                if r[0] > r[-1]: continue
                o = (s[0],) + r
                if any((o[i], o[(i + 1) % k]) not in wit for i in range(k)): continue
                for ws in product(*(wit[o[i], o[(i + 1) % k]] for i in range(k))):
                    if any(ws[i][0] == ws[i - 1][0] for i in range(k)): continue
                    cy, base = [], 0
                    for i in range(k):
                        c = groups[o[i]]; p, q = c.index(ws[i - 1][2]), c.index(ws[i][1])
                        seg = c[p:q + 1] if p <= q else c[q:p + 1][::-1]
                        base += (len(seg) - 1) // 2 + len(ws[i][3]) // 2; cy += seg + ws[i][3]
                    assert is_cycle(cy, name), 'lift'
                    assert (len(cy) - 1) // 2 == (k - 1) // 2 + base, 'cost'
                    st['lift %d' % k] += 1; done += 1
                    if done > 200: return

def facts():
    c20 = {frozenset((i, (i + 1) % 20)): ('o', i, (i + 1) % 20) for i in range(20)}
    c20[frozenset((0, 10))] = 0; c20[frozenset((5, 15))] = 1
    print('20-label example: alpha, theta =', alpha(set(range(20)), c20), theta(set(range(20)), c20))
    t = {frozenset((i, (i + 1) % 23)): ('o', i, (i + 1) % 23) for i in range(23)}
    for c, e in enumerate([(0, 15), (1, 14), (7, 17), (8, 16), (12, 19), (13, 18)]): t[frozenset(e)] = c
    a, b = alpha(set(range(23)), t), theta(set(range(23)), t)
    print('23-label graph: alpha, theta = %d, %d; vertex cover - matching = %d - %d = %d' % (a, b, 23 - a, 23 - b, b - a))

if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1); st = Counter()
    for _ in range(n): run(rng, st)
    facts(); print('PASS', n, 'instances', dict(st))
