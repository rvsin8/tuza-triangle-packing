"""Independent prover for the five-colour group lemma, and for four extra "gap" rows.

It does not read the author's certificate. States are merged up to colour renaming and
group reordering, so the proof is a DAG. Output: JSON lines used by the Lean generator.
Row format: name: (packing <= p, cover >= q, admissible tuples of odd cycle lengths).
"""
import json, sys, time
from itertools import combinations, permutations
ROWS = {
 'gap1': (1, 2, [(3,)]),
 'gap2': (2, 3, [(3,), (5,)]),
 'gap3': (3, 4, [(3,), (5,), (7,)]),
 'gap4': (4, 5, [(3,), (5,), (7,), (9,)]),
 'row24': (2, 4, [(3, 3)]),
 'row25': (2, 5, []),
 'row14': (1, 4, []),
 'row35': (3, 5, [(3, 3), (3, 5)]),
}
PERMS = list(permutations(range(5)))
PT = [[sum(1 << p[c] for c in range(5) if m >> c & 1) for m in range(32)] for p in PERMS]

def canon(S, L):
    """Return (key, order, perm index); key is the relabelled state itself."""
    n = len(S); best = None
    nb = [[j for j in range(n) if L[i] >> j & 1] for i in range(n)]
    for pi, t in enumerate(PT):
        m = [t[x] for x in S]
        srt = tuple(sorted(m))
        if best and srt > best[0][0]: continue
        c = m
        for _ in range(3):
            sig = [(c[i], tuple(sorted(c[j] for j in nb[i]))) for i in range(n)]
            rk = {s: r for r, s in enumerate(sorted(set(sig)))}
            c = [rk[s] for s in sig]
        # refined colours start from masks, so ordering by them orders masks too
        o = sorted(range(n), key=lambda i: (m[i], c[i], i))
        inv = {v: r for r, v in enumerate(o)}
        E = tuple(sorted((min(inv[i], inv[j]), max(inv[i], inv[j])) for i in range(n) for j in nb[i] if i < j))
        k = (tuple(m[i] for i in o), E)
        if best is None or k < best[0]: best = (k, o, pi)
    return best

def cycles(S, L, k):
    """All witnessed cycles of odd length k: (vertices, witnesses), witness 5 = link."""
    n = len(S); out = []; seen = set()
    def opts(x, y): return [c for c in range(5) if (S[x] & S[y]) >> c & 1] + ([5] if L[x] >> y & 1 else [])
    O = [[opts(x, y) if x != y else [] for y in range(n)] for x in range(n)]
    def rec(path, ws, used):
        x = path[-1]
        if len(path) == k:
            for w in O[x][path[0]]:
                if (w == 5 or (w != ws[-1] and w != ws[0])):
                    seen.add(used); out.append((used, list(path), ws + [w])); return True
            return False
        for y in range(path[0] + 1, n):
            if used >> y & 1 or (used | 1 << y) in seen and len(path) == k - 1: continue
            for w in O[x][y]:
                if ws and w != 5 and w == ws[-1]: continue
                rec(path + [y], ws + [w], used | 1 << y)
    for s in range(n): rec([s], [], 1 << s)
    return out

def leaf(S, L, goals):
    C = {}
    for g in goals:
        for k in g:
            if k not in C: C[k] = cycles(S, L, k) if len(S) >= k else []
        if len(g) == 1:
            if C[g[0]]: return [C[g[0]][0][1:]]
        else:
            for a in C[g[0]]:
                for b in C[g[1]]:
                    if not a[0] & b[0]: return [a[1:], b[1:]]

def cover(S, L, q):
    """A cheap cover minimising the number of children."""
    n = len(S)
    def pairs(left, d):
        if len(left) <= d: return []
        if len(left) > 2 * d: return None
        i, rest = left[0], left[1:]
        for j in rest:
            if L[i] >> j & 1:
                r = pairs([x for x in rest if x != j], d - 1)
                if r is not None: return [(i, j)] + r
        return pairs(rest, d - 1)
    for cnt in range(q - 1, -1, -1):
        for m in range(32):
            if m.bit_count() == cnt:
                left = [i for i in range(n) if not S[i] & m]
                P = pairs(left, q - 1 - cnt)
                if P is not None: return m, P, [i for i in left if all(i not in e for e in P)]
    return None

def prove(name, limit):
    p, q, goals = ROWS[name]; ids = {}; nodes = []; t0 = time.time(); stat = {'L': 0, 'I': 0, 'C': 0}; big = 0
    sys.setrecursionlimit(10000)
    def visit(S, L):
        nonlocal big
        key, o, pi = canon(S, L)
        if key in ids: return [ids[key], o, list(PERMS[pi])]
        if len(ids) > limit: raise RuntimeError('limit')
        T, E = key; n = len(T); big = max(big, n); A = [0] * n
        for i, j in E: A[i] |= 1 << j; A[j] |= 1 << i
        lf = leaf(T, A, goals)
        if lf: node = ['L', lf]; stat['L'] += 1
        else:
            best = None
            def ind(cur, start):
                nonlocal best
                if len(cur) == p + 1:
                    fr = [x for x in cur if A[x].bit_count() < 2]; b = len(fr) * (len(fr) - 1) // 2
                    if best is None or b < best[0]: best = (b, list(cur))
                    return
                for i in range(start, n):
                    if all(not T[i] & T[j] and not A[i] >> j & 1 for j in cur): ind(cur + [i], i + 1)
            ind([], 0)
            kids = []
            if best:
                stat['I'] += 1
                for x, y in combinations(best[1], 2):
                    if A[x].bit_count() < 2 and A[y].bit_count() < 2:
                        B = A[:]; B[x] |= 1 << y; B[y] |= 1 << x
                        kids.append([x, y, visit(T, B)])
                node = ['I', best[1], kids]
            else:
                cv = cover(T, A, q)
                if cv is None: raise RuntimeError(f'{name}: STUCK (possible counterexample) {key}')
                stat['C'] += 1
                for m in range(1, 32):
                    if not m & cv[0]: kids.append([m, visit(T + (m,), A + [0])])
                node = ['C', cv, kids]
        ids[key] = len(nodes); nodes.append([list(T), [list(e) for e in E], node]); return [ids[key], o, list(PERMS[pi])]
    # canonical states are sorted, so children reference strictly earlier nodes
    visit((), [])
    print(name, 'PROVED nodes', len(nodes), stat, 'max groups', big, f'{time.time()-t0:.1f}s', flush=True)
    return nodes

if __name__ == '__main__':
    for name in sys.argv[2:]:
        nodes = prove(name, 400000)
        with open(f'{sys.argv[1]}/{name}.json', 'w') as f:
            for x in nodes: f.write(json.dumps(x, separators=(',', ':')) + '\n')
