"""Independent checker for tuza-five's groups.cert.gz (all eight trees).

Written from the rules in Five.tex Section 5; it shares no code with verify.cpp.
Differences by design: bitmasks instead of strings, an explicit stack instead of
recursion, covers priced by a maximum matching (cost = |left| - matching) instead
of enumerating partitions, cycles checked by a set DP instead of backtracking.
Usage: python3 check_trace.py groups.cert.gz [--mutate N]
"""
import gzip, random, sys
from functools import lru_cache
from itertools import combinations
from collections import Counter

class Bad(Exception): pass
def need(x, m):
    if not x: raise Bad(m)

def matching(vs, L):
    """Maximum matching of the link graph on the bitmask vs (max degree 2)."""
    if not vs: return 0
    v = vs & -vs; i = v.bit_length() - 1; vs ^= v
    best = matching(vs, L); m = L[i] & vs
    while m:
        b = m & -m; m ^= b
        best = max(best, 1 + matching(vs ^ b, L))
    return best

def wcycle(q, S, L):
    k = len(q)
    opts = []
    for i in range(k):
        x, y = q[i], q[(i + 1) % k]
        o = {c for c in range(5) if (S[x] & S[y]) >> c & 1}
        if L[x] >> y & 1: o.add(('link', min(x, y), max(x, y)))
        opts.append(o)
    reach = {(a, a) for a in opts[0]}
    for o in opts[1:]:
        reach = {(f, b) for f, a in reach for b in o if a != b}
    return any(f != l for f, l in reach)

def roots():
    for k in range(6):
        s = [1 << i for i in range(k)] + [1 << i | 1 << j for i, j in combinations(range(k, 5), 2)]
        yield 2, 4, k, s
    yield 2, 5, 5, [1, 2, 4, 8, 16]
    yield 3, 5, 5, [1, 2, 4, 8, 16]

def check(lines):
    pos = 0; report = []
    for p, q, k, s in roots():
        start = pos; stats = Counter(); big = 0
        stack = [(tuple(s), (0,) * len(s))]
        while stack:
            S, L = stack.pop(); n = len(S); big = max(big, n)
            need(pos < len(lines), 'truncated'); row = lines[pos]; pos += 1
            need(row, 'empty row'); kind, arg = row[0], row[1:]; stats[kind] += 1; kids = []
            if kind == 'C':
                need(set(arg) <= set('abcde') and len(set(arg)) == len(arg), 'colours')
                paid = sum(1 << ord(c) - 97 for c in arg)
                left = sum(1 << i for i in range(n) if not S[i] & paid)
                need(len(arg) + left.bit_count() - matching(left, L) < q, 'cover too dear')
                kids = [(S + (m,), L + (0,)) for m in range(1, 32) if not m & paid
                        and not (m.bit_count() == 1 and m >= 1 << k)]
            else:
                ix = [ord(c) - 97 for c in arg]
                need(len(set(ix)) == len(ix) and all(0 <= i < n for i in ix), 'indices')
                if kind == 'I':
                    need(len(ix) == p + 1 and ix == sorted(ix), 'tuple')
                    for x, y in combinations(ix, 2):
                        need(not S[x] & S[y] and not L[x] >> y & 1, 'not independent')
                        if L[x].bit_count() < 2 and L[y].bit_count() < 2:
                            M = list(L); M[x] |= 1 << y; M[y] |= 1 << x
                            kids.append((S, tuple(M)))
                else:
                    need(q == p + 2, 'cycle leaf in impossibility row')
                    need((kind, len(ix)) == ('T', 6) or (kind, len(ix), p) == ('P', 8, 3), 'leaf shape')
                    need(wcycle(ix[:3], S, L) and wcycle(ix[3:], S, L), 'cycle')
            stack.extend(reversed(kids))
        report.append((p, q, k, pos - start, dict(sorted(stats.items())), big))
    need(pos == len(lines), 'trailing data')
    return pos, report

if __name__ == '__main__':
    L = gzip.open(sys.argv[1], 'rt').read().split('\n')
    need(L.pop() == '', 'final newline')
    if '--mutate' in sys.argv:
        # Corrupt rows of the first seven (small) trees; expect rejections.
        N = int(sys.argv[-1]); rnd = random.Random(1); rej = 0; surv = []
        small = 17458
        for _ in range(N):
            M = L[:]; i = rnd.randrange(small); r = M[i]; op = rnd.randrange(3)
            if op == 0: del M[i]
            elif op == 1: M.insert(i, r)
            else:
                j = rnd.randrange(len(r)); M[i] = r[:j] + rnd.choice('abcdefghijICTP') + r[j+1:]
                if M[i] == r: continue
            try: check(M); surv.append((op, r, M[i]))
            except Bad: rej += 1
        print('mutations rejected', rej, 'accepted', len(surv), surv[:8])
    else:
        n, rep = check(L)
        for r in rep: print(*r)
        print('INDEPENDENT PASS', len(rep), 'trees', n, 'nodes')
