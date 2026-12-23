"""The case m(e) <= 2 of Theorem 1 and classical alpha-critical graphs. Needs networkx and nauty (geng).
Usage: critical_graphs.py [geng]      Takes a few seconds.
1. Lists connected alpha-critical graphs with minimum degree >= 3 and |E|-|V| <= 6, and says whether some way of splitting
   them down to maximum degree 3 leaves no two vertex-disjoint odd cycles.
2. Identifies the core of the paper's 23-label graph.
3. Tests the 1975 conjecture of Jeurissen (as reviewed in Zbl 0311.05129) on that graph and on a 15-vertex one."""
import itertools,re,subprocess,sys
import networkx as nx
sys.setrecursionlimit(10000)
G=sys.argv[1] if len(sys.argv)>1 else 'nauty-geng'
def dec(s):
    n=ord(s[0])-63;b=''.join(format(ord(c)-63,'06b') for c in s[1:]);k=0;E=[]
    for j in range(1,n):
        for i in range(j):
            if b[k]=='1':E.append((i,j))
            k+=1
    return n,E
def alpha(n,E):
    N=[0]*n
    for a,b in E:N[a]|=1<<b;N[b]|=1<<a
    def f(m):
        if not m:return 0
        v=m.bit_length()-1;m^=1<<v
        r=1+f(m&~N[v])
        return r if not N[v]&m else max(r,f(m))
    return f((1<<n)-1)
def pairings(nb):
    # ways to replace a vertex by a tree of splits with every part of degree <=3, as nested pairs of edge sets
    nb=list(nb)
    if len(nb)<=3: yield ('leaf',tuple(nb)); return
    f=nb[0]
    for r in range(1,len(nb)-2):
        for c in itertools.combinations(nb[1:],r):
            A=(f,)+c;B=tuple(x for x in nb if x not in A)
            if len(B)<2: continue
            yield A,B
def split_once(n,E,v):
    inc=[i for i,e in enumerate(E) if v in e]
    for A,B in pairings(inc):
        F=[]
        for i,(a,b) in enumerate(E):
            w=n if i in B else v
            F.append((w if a==v else a,w if b==v else b))
        yield n+2,F+[(v,n+1),(n+1,n)]
def splits(n,E):
    d=[0]*n
    for a,b in E:d[a]+=1;d[b]+=1
    v=next((v for v in range(n) if d[v]>3),None)
    if v is None: yield n,E;return
    for n2,E2 in split_once(n,E,v): yield from splits(n2,E2)
def two_odd(n,E):
    N=[[] for _ in range(n)]
    for a,b in E:N[a].append(b);N[b].append(a)
    def bip(m):
        col={}
        for s in range(n):
            if m>>s&1 or s in col:continue
            col[s]=0;st=[s]
            while st:
                x=st.pop()
                for y in N[x]:
                    if m>>y&1:continue
                    if y not in col:col[y]=1-col[x];st.append(y)
                    elif col[y]==col[x]:return False
        return True
    def dfs(s,x,m,l):
        for y in N[x]:
            if y==s and l>2 and l%2 and not bip(m):return True
            if y>s and not m>>y&1 and dfs(s,y,m|1<<y,l+1):return True
        return False
    return any(dfs(s,s,1<<s,1) for s in range(n))
worst={}
for k in range(1,7):
    tot=0
    for n in range(4,2*k+1):
        m=n+k
        if m>n*(n-1)//2 or 2*m<3*n:continue
        for g6 in subprocess.run([G,'-cq','-d3',str(n),f'{m}:{m}'],capture_output=True,text=True,check=True).stdout.split():
            tot+=1;_,E=dec(g6);a=alpha(n,E)
            if any(alpha(n,E[:i]+E[i+1:])==a for i in range(m)):continue
            sp=[two_odd(*x) for x in splits(n,E)];worst[g6]=(k,n-2*a,sp.count(False))
            print(f'|E|-|V|={k} n={n} defect={n-2*a} graph6={g6} splittings={len(sp)}, without two disjoint odd cycles={sp.count(False)}')
    print(f'|E|-|V|={k}: {tot} graphs examined')
low={g:(d,b) for g,(k,d,b) in worst.items() if k<=5}
assert sorted(d for d,b in low.values())==[2,3,3,3] and all(b==0 for d,b in low.values() if d>=3)
assert [g for g,(k,d,b) in worst.items() if d>=3 and b]==['HCRbdO{']
print('PASS up to 5: only K4 and three graphs of defect 3, all with two disjoint odd cycles; at 6 exactly one core fails')

src=open(__file__.rsplit('/',2)[0]+'/lean/Obstruction.lean').read() if '/' in __file__ else open('../lean/Obstruction.lean').read()
A=eval(re.search(r'def nbs[^\n]*\n\s*(\[.*\])',src)[1]);T=nx.Graph((i,j) for i in range(23) for j in A[i])
K=T.copy()
while True:
    v=next((v for v in K if K.degree(v)==2 and not K.has_edge(*K[v])),None)
    if v is None:break
    x,y=K[v];new=(set(K[x])|set(K[y]))-{v,x,y};K.remove_nodes_from([x,y]);K.add_edges_from((v,w) for w in new)
assert nx.is_isomorphic(K,nx.from_graph6_bytes(b'HCRbdO{')); print('PASS the 23-label graph reduces to that core')
Q=nx.Graph([(0,3),(0,5),(0,7),(1,4),(1,6),(1,11),(2,7),(2,10),(2,11),(3,6),(3,13),(4,7),(4,8),(5,12),(5,13),(6,9),(8,9),(8,14),(9,10),(11,12),(13,14)])
for name,H in (('23-label graph',T),('15-vertex graph',Q)):
    cyc=[frozenset(frozenset(p) for p in zip(c,c[1:]+c[:1])) for c in nx.simple_cycles(H) if len(c)%2]
    b=len(H)-max(map(len,nx.find_cliques(nx.complement(H))));mu=len(nx.max_weight_matching(H,True))
    assert b-mu==2 and all(x&y for x,y in itertools.combinations(cyc,2))
    print(f'PASS {name}: cover {b}, matching {mu}, but no two edge-disjoint odd cycles')
