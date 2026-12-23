// Exhaustive search for a counterexample to Section 4 of Five.tex (packing one, cover >= 3).
//
// Claim attacked: valid groups on five colours with a = 1 and t >= 3 always contain two vertex-disjoint
// lifted triangles that leave at least one positive even interval untraversed.
//
// This does not follow the paper's case split. A record is a set of chains (ordered marks, each a set of
// colours) and links attached to chosen chain ends. A hypothetical counterexample is grown by
//   LINK   two groups with disjoint supports and no link must be linked (a = 1): try all end pairs;
//   COVER  two resources covering every recorded group cannot cover all groups (t >= 3): add a group avoiding
//          the paid colours, in every possible chain structure.
// A branch closes when the two lifts exist, or the host rules it out. The number of groups is not bounded in
// advance. Degree rule: (#colours at a mark) + (#ordinary adjacencies) <= 3.
// Host rules: two colours are together on at most one label; three colours are never in pairs on three labels.
// Usage: split_check [--no-host]      (--no-host drops the host rules)
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstring>
#include <set>
#include <unordered_set>
#include <string>
#include <vector>
using namespace std;
typedef vector<int> Chain;                      // colour mask of each mark, in order
struct Link { int g, s, h, r; };                // end s of group g -- end r of group h (single mark: side 0)
struct Rec { vector<Chain> gs; vector<Link> ls; };
static bool HOST = true;
static int pc(int x) { return __builtin_popcount(x); }
static int supp(const Chain& c) { int m = 0; for (int x : c) m |= x; return m; }
static vector<Chain> opts[32];                  // all chains with support inside the mask

static void build() {
  vector<Chain> on[32];
  for (int m = 1; m < 32; m++) {
    set<Chain> out; vector<int> p;
    for (int c = 0; c < 5; c++) if (m >> c & 1) p.push_back(c);
    int n = p.size();
    if (n <= 3) out.insert(Chain{m});
    do for (int f = 1; f <= 2; f++) for (int l = 1; l <= 2; l++) if (f + l <= n) {
      Chain c; int a = 0, b = 0;
      for (int i = 0; i < f; i++) a |= 1 << p[i];
      c.push_back(a);
      for (int i = f; i < n - l; i++) c.push_back(1 << p[i]);
      for (int i = n - l; i < n; i++) b |= 1 << p[i];
      c.push_back(b);
      Chain r(c.rbegin(), c.rend()); out.insert(min(c, r));
    } while (next_permutation(p.begin(), p.end()));
    on[m].assign(out.begin(), out.end());
  }
  for (int a = 0; a < 32; a++) for (int m = 1; m < 32; m++) if (!(m & ~a))
    opts[a].insert(opts[a].end(), on[m].begin(), on[m].end());
}
static vector<int> freeEnds(const Rec& R, int i) {
  const Chain& c = R.gs[i]; int used[2] = {0, 0};
  for (auto& l : R.ls) { if (l.g == i) used[l.s]++; if (l.h == i) used[l.r]++; }
  vector<int> o;
  if (c.size() == 1) { if (pc(c[0]) + used[0] + 1 <= 3) o.push_back(0); return o; }
  if (!used[0] && pc(c[0]) == 1) o.push_back(0);
  if (!used[1] && pc(c.back()) == 1) o.push_back(1);
  return o;
}
static bool hostOK(const Rec& R) {
  int w[5][5]; memset(w, -1, sizeof w); int id = 0;
  for (auto& c : R.gs) for (int m : c) { id++;
    for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) if ((m >> a & 1) && (m >> b & 1)) {
      if (w[a][b] >= 0) return false;
      w[a][b] = id; } }
  for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) for (int c = b + 1; c < 5; c++) {
    int x = w[a][b], y = w[a][c], z = w[b][c];
    if (x >= 0 && y >= 0 && z >= 0 && x != y && y != z && x != z) return false; }
  return true;
}
struct Seg { int g, lo, hi; };
struct Lift { Seg s[3]; int cost; };
static bool closed(const Rec& R) {
  int n = R.gs.size(), total = 0;
  for (auto& c : R.gs) total += (int)c.size() - 1;
  if (!total || n < 5) return false;            // two triangles use at least five groups
  struct W { int id, a, b; };
  static vector<W> w[16][16];
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) { w[i][j].clear();
    for (int a = 0; a < (int)R.gs[i].size(); a++) for (int b = 0; b < (int)R.gs[j].size(); b++)
      for (int c = 0; c < 5; c++) if ((R.gs[i][a] & R.gs[j][b]) >> c & 1) w[i][j].push_back({c, a, b}); }
  int id = 5;
  for (auto l : R.ls) { if (l.g > l.h) { swap(l.g, l.h); swap(l.s, l.r); }
    w[l.g][l.h].push_back({id++, l.s ? (int)R.gs[l.g].size() - 1 : 0, l.r ? (int)R.gs[l.h].size() - 1 : 0}); }
  vector<Lift> L;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) for (int k = j + 1; k < n; k++)
    for (auto& x : w[i][j]) for (auto& y : w[i][k]) if (y.id != x.id) for (auto& z : w[j][k])
      if (z.id != x.id && z.id != y.id) {
        Lift t{{{i, min(x.a, y.a), max(x.a, y.a)}, {j, min(x.b, z.a), max(x.b, z.a)},
                {k, min(y.b, z.b), max(y.b, z.b)}}, 0};
        for (auto& s : t.s) t.cost += s.hi - s.lo;
        for (auto& u : L) if (u.cost + t.cost < total) { bool ok = true;
          for (auto& p : u.s) for (auto& q : t.s) if (p.g == q.g && p.lo <= q.hi && q.lo <= p.hi) ok = false;
          if (ok) return true; }
        L.push_back(t); }
  return false;
}
// Largest paid colour set among pairs of resources covering all recorded groups; -1 if there is none.
static int cover(const Rec& R) {
  int n = R.gs.size(), full = (1 << n) - 1; vector<pair<int,int>> r;
  for (int c = 0; c < 5; c++) { int m = 0; for (int i = 0; i < n; i++) if (supp(R.gs[i]) >> c & 1) m |= 1 << i;
    r.push_back({m, 1 << c}); }
  for (auto& l : R.ls) r.push_back({1 << l.g | 1 << l.h, 0});
  for (int i = 0; i < n; i++) r.push_back({1 << i, 0});
  int best = -1;
  for (size_t i = 0; i < r.size(); i++) for (size_t j = i + 1; j < r.size(); j++)
    if ((r[i].first | r[j].first) == full) { int p = r[i].second | r[j].second;
      if (best < 0 || pc(p) > pc(best)) best = p; }
  return best;
}
static vector<array<int,32>> perm;
static string canon(const Rec& R) {             // colour renaming, group order, chain reversal
  string best; int n = R.gs.size();
  for (auto& t : perm) {
    vector<pair<string,int>> it; vector<int> fl(n), ix(n);
    for (int i = 0; i < n; i++) { string s; for (int m : R.gs[i]) s += char('A' + t[m]);
      string r(s.rbegin(), s.rend()); if (r < s) { fl[i] = 1; s = r; } it.push_back({s, i}); }
    sort(it.begin(), it.end()); string k;
    for (int i = 0; i < n; i++) { ix[it[i].second] = i; k += it[i].first + '|'; }
    if (!best.empty() && best.compare(0, k.size(), k) < 0) continue;
    vector<string> e;
    for (auto& l : R.ls) {
      string a{char('0' + ix[l.g]), char('0' + (R.gs[l.g].size() > 1 ? l.s ^ fl[l.g] : 0))};
      string b{char('0' + ix[l.h]), char('0' + (R.gs[l.h].size() > 1 ? l.r ^ fl[l.h] : 0))};
      e.push_back(min(a, b) + max(a, b)); }
    sort(e.begin(), e.end()); for (auto& s : e) k += s;
    if (best.empty() || k < best) best = k;
  }
  return best;
}
int main(int argc, char** argv) {
  if (argc > 1 && !strcmp(argv[1], "--no-host")) HOST = false;
  build(); array<int,5> p{0, 1, 2, 3, 4};
  do { array<int,32> t{}; for (int m = 0; m < 32; m++) for (int c = 0; c < 5; c++) if (m >> c & 1) t[m] |= 1 << p[c];
       perm.push_back(t); } while (next_permutation(p.begin(), p.end()));
  unordered_set<string> seen; vector<Rec> st{Rec{}};
  long goal = 0, host = 0, dead = 0; size_t big = 0;
  while (!st.empty()) {
    Rec R = st.back(); st.pop_back();
    if (HOST && !hostOK(R)) { host++; continue; }
    if (closed(R)) { goal++; continue; }
    if (!seen.insert(canon(R)).second) continue;
    if (seen.size() % 1000000 == 0) fprintf(stderr, "%zu records, stack %zu\n", seen.size(), st.size());
    int n = R.gs.size(); big = max(big, R.gs.size());
    if (n > 15) { puts("FAIL: record too large"); return 2; }
    size_t few = 1e9; int bi = -1, bj = -1;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (!(supp(R.gs[i]) & supp(R.gs[j]))) {
      bool have = false;
      for (auto& l : R.ls) if ((l.g == i && l.h == j) || (l.g == j && l.h == i)) have = true;
      if (have) continue;
      size_t c = freeEnds(R, i).size() * freeEnds(R, j).size();
      if (c < few) { few = c; bi = i; bj = j; } }
    if (bi >= 0) {
      if (!few) dead++;
      for (int a : freeEnds(R, bi)) for (int b : freeEnds(R, bj)) { Rec Q = R; Q.ls.push_back({bi, a, bj, b}); st.push_back(Q); }
      continue;
    }
    int paid = cover(R);
    if (paid < 0) {
      printf("COUNTEREXAMPLE\n");
      for (auto& c : R.gs) { for (int m : c) { for (int k = 0; k < 5; k++) if (m >> k & 1) putchar('A' + k); putchar(' '); } puts(""); }
      for (auto& l : R.ls) printf("link %d.%d-%d.%d\n", l.g, l.s, l.h, l.r);
      return 1;
    }
    for (auto& c : opts[31 & ~paid]) { Rec Q = R; Q.gs.push_back(c); st.push_back(Q); }
  }
  printf("PASS (host rules %s): %zu records; closed by two lifts %ld, by host rules %ld, by link capacity %ld; largest record %zu groups\n",
         HOST ? "on" : "off", seen.size(), goal, host, dead, big);
}
