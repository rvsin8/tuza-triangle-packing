// Randomised falsification test of the positive theorem (Five.tex, Theorem 1).
// Instances are abstract interaction systems meeting exactly the properties the proof uses:
//  * ordinary conflicts form paths/cycles; #colours + ordinary degree <= 3 at a label;
//  * two colours share at most one label; no three colours pairwise on three distinct labels;
//  * no closed walk of length 3 or 5 with consecutive names distinct (K4/W5 exclusion).
// nu, tau are computed by exhaustive enumeration; the conclusion (tau-nu disjoint odd cycles
// with total (|C|-1)/2 <= nu) is decided by exhaustive cycle enumeration. No part of the
// paper's proof (groups, chains, certificate) is used.
// Usage: falsify COLOURS SECONDS SEED [mode]
//  mode 0 general; 1 one circuit, one colour per mark, biased lengths (near the known
//  six-colour obstruction); 2 the known 23-label obstruction itself (must report a FAILURE).
#include <bits/stdc++.h>
using namespace std;
mt19937_64 R; int rnd(int n){return R()%n;}
struct Cyc{unsigned m;int c;};
int main(int c,char**v){
  int K=atoi(v[1]); double T=atof(v[2]); R.seed(atoi(v[3])); int mode=c>4?atoi(v[4]):0;
  auto t0=chrono::steady_clock::now(); long made=0,kept=0,gap[8]={},fail=0,capped=0,brute=0;
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T&&!(mode==2&&made)){
    made++;
    int n=mode==2?12:mode==1?max(2*K,8)+rnd(15-max(2*K,8)):5+rnd(10);
    vector<int> col(n,0),deg(n,0); struct Iv{int a,b,L;}; vector<Iv> iv;
    vector<vector<int>> comps; int i=0;
    if(mode){ vector<int>q(n); iota(q.begin(),q.end(),0); comps.push_back(q); static const int B[8]={1,1,1,1,2,3,4,5};
      static const int pos[13]={0,1,7,8,12,13,14,15,16,17,18,19,23};
      for(int j=0;j<n;j++)iv.push_back({j,(j+1)%n,mode==2?pos[j+1]-pos[j]:B[rnd(8)]}); }
    else while(i<n){int s=min(n-i,1+rnd(8)); vector<int>q; for(int j=0;j<s;j++)q.push_back(i++);
      comps.push_back(q); for(int j=0;j+1<s;j++)iv.push_back({q[j],q[j+1],1+rnd(4)});
      if(s>=2&&rnd(3)==0)iv.push_back({q[s-1],q[0],1+rnd(4)});
      else if(s==1&&rnd(4)==0)iv.push_back({q[0],q[0],4+rnd(6)}); }
    for(auto&e:iv)deg[e.a]++,deg[e.b]++;
    bool ok=true;
    if(mode==1){vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);for(int j=0;j<n;j++)col[p[j]]=1<<(j<2*K?j/2:rnd(K));}
    else if(mode==2){static const int C[12]={0,1,2,3,4,5,1,0,3,2,5,4};for(int j=0;j<12;j++)col[j]=1<<C[j];}
    else for(int j=0;j<n;j++){int cap=3-deg[j],k=1+(cap>1&&rnd(2))+(cap>2&&rnd(2)); while(__builtin_popcount(col[j])<k)col[j]|=1<<rnd(K);}
    for(int a=0;a<n&&ok;a++)for(int b=a+1;b<n;b++)if(__builtin_popcount(col[a]&col[b])>1){ok=false;break;}
    if(!ok)continue;
    { // colour pairs on labels: triangle of colours on three distinct labels forbidden
      int L[6][6];memset(L,-1,sizeof L);
      for(int a=0;a<n;a++)for(int x=0;x<K;x++)for(int y=0;y<K;y++)if(x!=y&&col[a]>>x&1&&col[a]>>y&1)L[x][y]=a;
      for(int x=0;x<K;x++)for(int y=x+1;y<K;y++)for(int z=y+1;z<K;z++)
        if(L[x][y]>=0&&L[y][z]>=0&&L[x][z]>=0&&!(L[x][y]==L[y][z]&&L[y][z]==L[x][z]))ok=false; }
    if(!ok)continue;
    // length-one interval joining labels that also share a colour: two triangles would share two edges
    for(auto&e:iv)if(e.L==1&&(col[e.a]&col[e.b]))ok=false;
    for(size_t x=0;x<iv.size();x++)for(size_t y=0;y<x;y++)if(iv[x].L==1&&iv[y].L==1&&minmax(iv[x].a,iv[x].b)==minmax(iv[y].a,iv[y].b))ok=false;
    if(!ok)continue;
    // enumerate simple closed walks; name of a step: colour id, or 100+interval index
    struct Ed{int to,len,name;}; vector<vector<Ed>> A(n);
    for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b)for(int x=0;x<K;x++)if((col[a]&col[b])>>x&1)A[a].push_back({b,1,x});
    vector<Cyc> cy; map<unsigned,int> best; long steps=0;
    for(size_t x=0;x<iv.size();x++){auto&e=iv[x]; if(e.a==e.b){if(e.L&1){if(e.L<7)ok=false;best[1u<<e.a]=e.L/2;}}
      else A[e.a].push_back({e.b,e.L,100+(int)x}),A[e.b].push_back({e.a,e.L,100+(int)x});}
    function<void(int,int,unsigned,int,int,int)> rec=[&](int s,int u,unsigned m,int len,int last,int first){
      if(!ok||++steps>400000)return;
      for(auto&e:A[u]){ if(e.name==last)continue;
        if(e.to==s){ if(__builtin_popcount(m)<2||e.name==first)continue; int l=len+e.len;
          if(l&1){ if(l<=5){ok=false;return;} auto it=best.find(m); if(it==best.end()||it->second>l/2)best[m]=l/2; } }
        else if(e.to>s&&!(m>>e.to&1))rec(s,e.to,m|1u<<e.to,len+e.len,e.name,first<0?e.name:first); } };
    for(int s=0;s<n&&ok;s++)rec(s,s,1u<<s,0,-1,-1);
    if(!ok)continue; if(steps>400000){capped++;continue;}
    kept++;
    vector<unsigned> conf(n,0); for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&(col[a]&col[b]))conf[a]|=1u<<b;
    for(auto&e:iv)if(e.L==1&&e.a!=e.b)conf[e.a]|=1u<<e.b,conf[e.b]|=1u<<e.a;
    int nu=0; function<void(int,unsigned,unsigned)> ind=[&](int k,unsigned ch,unsigned ban){
      if(k==n){int s=__builtin_popcount(ch); for(auto&e:iv){int in=e.L-1; if(e.a==e.b){ // cycle through one mark
              if(ch>>e.a&1)in-=2; s+=(in+1)/2; } else {in-=(ch>>e.a&1)+(ch>>e.b&1); if(in>0)s+=(in+1)/2;}}
        nu=max(nu,s);return;}
      ind(k+1,ch,ban); if(!(ban>>k&1))ind(k+1,ch|1u<<k,ban|conf[k]); };
    ind(0,0,0);
    int tau=1e9; for(int p=0;p<1<<K;p++){ int s=__builtin_popcount(p);
      for(auto&q:comps){ // split component at paid marks, each run of r labels costs ceil(r/2)
        int m=q.size(); vector<int> gapL; bool cyc=false; int closing=0;
        vector<int> Ls; for(auto&e:iv)if(e.a>=q[0]&&e.a<=q.back()){ if(e.a==q.back()&&(e.b==q[0])&&!(m==2&&Ls.empty())){cyc=true;closing=e.L;} else Ls.push_back(e.L);}
        vector<char> seq; for(int j=0;j<m;j++){seq.push_back(col[q[j]]&p?1:0); int L=j+1<m?Ls[j]:(cyc?closing:1); for(int z=1;z<L;z++)seq.push_back(0);}
        int N=seq.size(),st=0; if(cyc){while(st<N&&!seq[st])st++; if(st==N){s+=(N+1)/2;continue;}}
        int run=0; for(int j=0;j<N;j++){if(seq[(st+j)%N]){s+=(run+1)/2;run=0;}else run++;} s+=(run+1)/2; }
      tau=min(tau,s);}
    int d=tau-nu; if(d<0){puts("BUG tau<nu");return 1;} gap[min(d,7)]++;
    for(auto&x:best)cy.push_back({x.first,x.second});
    sort(cy.begin(),cy.end(),[](Cyc a,Cyc b){return a.c<b.c;});
    function<bool(size_t,int,unsigned,int)> pick=[&](size_t s,int k,unsigned u,int bud){ if(!k)return true;
      for(size_t j=s;j<cy.size()&&cy[j].c*k<=bud;j++)if(!(cy[j].m&u)&&pick(j+1,k-1,u|cy[j].m,bud-cy[j].c))return true; return false;};
    if(!pick(0,d,0,nu)){ if(!fail++){printf("FIRST FAILURE nu=%d tau=%d n=%d\n colours:",nu,tau,n);for(int a:col)printf(" %d",a);puts("");for(auto&e:iv)printf(" (%d,%d;%d)",e.a,e.b,e.L);puts("");} }
  }
  printf("colours=%d made=%ld valid=%ld capped=%ld gap0=%ld gap1=%ld gap2=%ld gap3+=%ld FAILURES=%ld\n",K,made,kept,capped,gap[0],gap[1],gap[2],gap[3]+gap[4]+gap[5]+gap[6]+gap[7],fail);
}
