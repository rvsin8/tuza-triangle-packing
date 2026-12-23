/-
Sections 1 and 2 of Five.tex: the host graph, the selected triangles, the hypotheses of
Theorem 1, and the chain system they define. The axioms of `OK` are proved here from the host.
-/
import Terminal
namespace Tuza.Host
open Tuza

/-- A finite simple graph on the vertices `0, …, n-1`. -/
structure Graph (n : Nat) where
  Adj : Fin n → Fin n → Prop
  symm : ∀ {a b}, Adj a b → Adj b a
  irrefl : ∀ {a}, ¬ Adj a a

/-- An edge is written with its smaller end first, a triangle in increasing order. -/
abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Tri (n : Nat) := Fin n × Fin n × Fin n

variable {n : Nat}

def IsEdge (G : Graph n) (e : Edge n) : Prop := e.1 < e.2 ∧ G.Adj e.1 e.2
def IsTri (G : Graph n) (t : Tri n) : Prop :=
  t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2

/-- The three host edges of a triangle. -/
def edges (t : Tri n) : List (Edge n) := [(t.1, t.2.1), (t.1, t.2.2), (t.2.1, t.2.2)]

/-- `G` has no `K₄` as a subgraph. -/
def K4Free (G : Graph n) : Prop := ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c →
  G.Adj b d → G.Adj c d → False
/-- `G` has no wheel with five rim vertices as a subgraph (not necessarily induced). -/
def W5Free (G : Graph n) : Prop := ∀ h a b c d e, [h, a, b, c, d, e].Nodup →
  G.Adj h a → G.Adj h b → G.Adj h c → G.Adj h d → G.Adj h e →
  G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a → False

/-- `m(e)`: the number of selected triangles containing `e`. -/
def mult (F : List (Tri n)) (e : Edge n) : Nat := F.countP fun t => e ∈ edges t

/-- The nonexceptional edges of multiplicity two in a triangle. -/
def ord (F : List (Tri n)) (S : List (Edge n)) (t : Tri n) : List (Edge n) :=
  (edges t).filter fun e => e ∉ S ∧ mult F e = 2

/-- The hypotheses of Theorem 1, with at most `k` exceptional edges. -/
structure HypN (k : Nat) (G : Graph n) (F : List (Tri n)) (S : List (Edge n)) : Prop where
  k4 : K4Free G
  w5 : W5Free G
  nd : F.Nodup
  tri : ∀ t ∈ F, IsTri G t
  five : S.length ≤ k
  two : ∀ e, e ∉ S → mult F e ≤ 2
  most : ∀ t ∈ F, (ord F S t).length ≤ 2

/-- The hypotheses of Theorem 1: at most five exceptional edges. -/
abbrev Hyp (G : Graph n) (F : List (Tri n)) (S : List (Edge n)) : Prop := HypN 5 G F S

theorem edges_nodup {G : Graph n} {t : Tri n} (h : IsTri G t) : (edges t).Nodup := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h1, h2, _⟩ := h
  simp only [edges, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, Prod.mk.injEq,
    not_false_eq_true, List.nodup_nil, and_true] at h1 h2 ⊢
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> omega

/-! ### Two edges on a triangle -/

/-- The edge with ends `a, b` in either order. -/
def mk (a b : Fin n) : Edge n := if a < b then (a, b) else (b, a)

theorem mk_eq {a b c d : Fin n} (h : mk a b = mk c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mk at h; split at h <;> split at h <;> (injection h with h h'; subst h; subst h'; simp)

theorem mk_comm (a b : Fin n) : mk a b = mk b a := by
  unfold mk; split <;> split <;> first | rfl | omega | (congr 1 <;> omega)

/-- Two different edges of a triangle share a vertex, and the triangle is spanned by them. -/
theorem corner {G : Graph n} {t : Tri n} (h : IsTri G t) {e f : Edge n} (he : e ∈ edges t)
    (hf : f ∈ edges t) (ne : e ≠ f) : ∃ u v w, e = mk u v ∧ f = mk u w ∧ G.Adj u v ∧ G.Adj u w ∧
      G.Adj v w ∧ mk v w ∈ edges t := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only at h1 h2 h3 h4 h5
  have ab : mk a b = (a, b) := if_pos h1
  have ac : mk a c = (a, c) := if_pos (Fin.lt_trans h1 h2)
  have bc : mk b c = (b, c) := if_pos h2
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he hf ⊢
  rw [← ab, ← ac, ← bc] at he hf ⊢
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  · exact (ne rfl).elim
  · exact ⟨a, b, c, rfl, rfl, h3, h4, h5, by simp⟩
  · exact ⟨b, a, c, mk_comm _ _, rfl, G.symm h3, h5, h4, by simp⟩
  · exact ⟨a, c, b, rfl, rfl, h4, h3, G.symm h5, by simp [mk_comm c b]⟩
  · exact (ne rfl).elim
  · exact ⟨c, a, b, mk_comm _ _, mk_comm _ _, G.symm h4, G.symm h5, h3, by simp⟩
  · exact ⟨b, c, a, rfl, mk_comm _ _, h5, G.symm h3, G.symm h4, by simp [mk_comm c a]⟩
  · exact ⟨c, b, a, mk_comm _ _, mk_comm _ _, G.symm h5, G.symm h4, G.symm h3, by simp [mk_comm b a]⟩
  · exact (ne rfl).elim

/-- Host fact 1: two different edges lie together on at most one triangle. -/
theorem host2 {G : Graph n} {t t' : Tri n} (h : IsTri G t) (h' : IsTri G t') {e f : Edge n} (ne : e ≠ f)
    (he : e ∈ edges t) (hf : f ∈ edges t) (he' : e ∈ edges t') (hf' : f ∈ edges t') : t = t' := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨a', b', c'⟩ := t'
  obtain ⟨h1, h2, _⟩ := h
  obtain ⟨h1', h2', _⟩ := h'
  obtain ⟨p, q⟩ := e
  obtain ⟨r, s⟩ := f
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, ne_eq] at *
  omega

/-- Host fact 2: three different edges do not occur in pairs on three different triangles. -/
theorem host3 {G : Graph n} (k4 : K4Free G) {t1 t2 t3 : Tri n} (h1 : IsTri G t1) (h2 : IsTri G t2)
    (h3 : IsTri G t3) {c d e : Edge n} (cd : c ≠ d) (de : d ≠ e) (ce : c ≠ e)
    (c1 : c ∈ edges t1) (d1 : d ∈ edges t1) (d2 : d ∈ edges t2) (e2 : e ∈ edges t2)
    (c3 : c ∈ edges t3) (e3 : e ∈ edges t3) (n12 : t1 ≠ t2) : False := by
  obtain ⟨u, v, w, rfl, rfl, uv, uw, vw, m1⟩ := corner h1 c1 d1 cd
  obtain ⟨p, q, z, e', rfl, pq, pz, qz, _⟩ := corner h2 d2 e2 de
  obtain ⟨r, s, y, e'', e''', rs, ry, sy, _⟩ := corner h3 c3 e3 ce
  rcases mk_eq e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- all three edges pass through `u`
    rcases mk_eq e'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases mk_eq e''' with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
      · exact k4 u v w z uv uw pz vw sy qz
      · exact G.irrefl ry
    · rcases mk_eq e''' with ⟨h, _⟩ | ⟨h, h'⟩
      · subst h; exact G.irrefl uv
      · subst h'; exact ce rfl
  · -- the third edge leaves from `w`: it must be the third side of the first triangle
    have zv : z = v := by
      rcases mk_eq e'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases mk_eq e''' with ⟨h, h'⟩ | ⟨h, h'⟩
      · subst h; exact (G.irrefl uw).elim
      · subst h'; exact (G.irrefl qz).elim
      · subst h; exact (G.irrefl vw).elim
      · exact h'
    subst zv
    rw [mk_comm z] at m1
    exact n12 (host2 h1 h2 de d1 m1 d2 e2)

/-! ### Multiplicity two -/

theorem three_of_mult {F : List (Tri n)} {e : Edge n} {a b c : Tri n} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (ea : e ∈ edges a) (eb : e ∈ edges b) (ec : e ∈ edges c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ mult F e := by
  rw [mult, List.countP_eq_length_filter]
  exact nodup_len (l := [a, b, c]) (by simp [ab, ac, bc]) (by simp [ha, hb, hc, ea, eb, ec])

theorem two_of_mult {F : List (Tri n)} {e : Edge n} {a b : Tri n} (ha : a ∈ F) (hb : b ∈ F)
    (ea : e ∈ edges a) (eb : e ∈ edges b) (ab : a ≠ b) : 2 ≤ mult F e := by
  rw [mult, List.countP_eq_length_filter]
  exact nodup_len (l := [a, b]) (by simp [ab]) (by simp [ha, hb, ea, eb])

/-! ### The chain system of a family of triangles -/

def idx : Bool → Nat | false => 0 | true => 1

open Classical in
/-- Every triangle is a group with one position; its exceptional edges are its colours, and its at
most two nonexceptional edges of multiplicity two are its two ends. -/
noncomputable def sys (F : List (Tri n)) (S : List (Edge n)) : St (Tri n) where
  act := F
  len _ := 0
  at_ t c := if ∃ e, S[c.val]? = some e ∧ e ∈ edges t then some 0 else none
  lk t s t' r := t ∈ F ∧ t' ∈ F ∧ t ≠ t' ∧
    ∃ e : Edge n, (ord F S t)[idx s]? = some e ∧ (ord F S t')[idx r]? = some e

variable {G : Graph n} {F : List (Tri n)} {S : List (Edge n)}

theorem at_iff {t : Tri n} {c : Fin 5} {i} : (sys F S).at_ t c = some i ↔
    i = 0 ∧ ∃ e, S[c.val]? = some e ∧ e ∈ edges t := by
  simp only [sys]; split
  · next h => exact ⟨fun e => ⟨(Option.some.inj e).symm, h⟩, fun e => by rw [e.1]⟩
  · next h => simp [h]

theorem nodup_idx {α : Type _} {l : List α} (nd : l.Nodup) {i j : Nat} {a : α} (h : l[i]? = some a)
    (h' : l[j]? = some a) : i = j := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨hj, e'⟩ := List.getElem?_eq_some_iff.1 h'
  have pw := List.pairwise_iff_getElem.1 nd
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (pw i j hi hj h (e.trans e'.symm)).elim
  · exact h
  · exact (pw j i hj hi h (e'.trans e.symm)).elim

theorem ne_col {a b : Edge n} (h : a ∈ S) (h' : b ∉ S) : a ≠ b := by rintro rfl; exact h' h

theorem ord_mem {t : Tri n} {i : Nat} {e : Edge n} (h : (ord F S t)[i]? = some e) :
    e ∈ edges t ∧ e ∉ S ∧ mult F e = 2 := by
  have := List.mem_of_getElem? h
  simpa [ord] using this

theorem idx_inj {s r} (h : idx s = idx r) : s = r := by cases s <;> cases r <;> simp [idx] at h ⊢

/-- The degree rule: at most three edges of a triangle are colours or lead to ordinary neighbours. -/
theorem four {t : Tri n} {a b c d : Edge n} (h : [a, b, c, d].Nodup) (h' : ∀ e ∈ [a, b, c, d], e ∈ edges t) :
    False := by
  have := nodup_len h h'; simp [edges] at this

/-- The axioms of a chain system hold for the triangles of the host. -/
theorem sys_ok (H : Hyp G F S) (sn : S.Nodup) : OK (sys F S) where
  nd := H.nd
  lk_act h := h.1
  pos_le _ h := by rw [(at_iff.1 h).1]; exact Nat.zero_le _
  marked t _ := by
    rcases Classical.em (∃ c, (sys F S).at_ t c = some 0) with h | h
    · right; intro i hi; rw [Nat.le_zero.1 hi]; exact h
    · left; refine ⟨rfl, fun c => ?_⟩
      cases e : (sys F S).at_ t c with
      | none => rfl
      | some i => rw [(at_iff.1 e).1] at e; exact (h ⟨c, e⟩).elim
  symm := by rintro g s h r ⟨a, b, c, e, x, y⟩; exact ⟨b, a, c.symm, e, y, x⟩
  noself h := h.2.2.1 rfl
  one := by
    rintro g s h r h' r' ⟨a, b, c, e, x, y⟩ ⟨_, b', c', e', x', y'⟩
    rw [x] at x'; cases x'
    obtain ⟨m, _, m2⟩ := ord_mem x
    have : h = h' := Classical.byContradiction fun n => by
      have := three_of_mult a b b' m (ord_mem y).1 (ord_mem y').1 c c' n
      omega
    subst this
    exact ⟨rfl, idx_inj (nodup_idx ((edges_nodup (H.tri _ b)).sublist List.filter_sublist) y y')⟩
  deg2 := by
    intro g c d i hg n a b l r
    obtain ⟨rfl, e, x, m⟩ := at_iff.1 a
    obtain ⟨_, e', x', m'⟩ := at_iff.1 b
    obtain ⟨_, _, _, _, _, f, y, _⟩ := l.resolve_left (by omega)
    obtain ⟨_, _, _, _, _, f', y', _⟩ := r.resolve_left (by simp [sys])
    have o1 := ord_mem y; have o2 := ord_mem y'
    have s1 := List.mem_of_getElem? x; have s2 := List.mem_of_getElem? x'
    refine four (t := g) (a := e) (b := e') (c := f) (d := f') ?_ (by simp [m, m', o1.1, o2.1])
    have ff : f ≠ f' := by
      rintro rfl
      have := nodup_idx ((edges_nodup (H.tri _ hg)).sublist List.filter_sublist) y y'
      simp [idx] at this
    have ee : e ≠ e' := by rintro rfl; exact n (Fin.ext (nodup_idx sn x x'))
    simp [ff, ee, ne_col s1 o1.2.1, ne_col s1 o2.2.1, ne_col s2 o1.2.1, ne_col s2 o2.2.1]
  deg3 := by
    intro g c d e i hg n n' n'' a b k l
    obtain ⟨rfl, e1, x1, m1⟩ := at_iff.1 a
    obtain ⟨_, e2, x2, m2⟩ := at_iff.1 b
    obtain ⟨_, e3, x3, m3⟩ := at_iff.1 k
    have : ∃ f, f ∈ edges g ∧ f ∉ S := by
      rcases l with l | l
      · obtain ⟨_, _, _, _, _, f, y, _⟩ := l.resolve_left (by omega); exact ⟨f, (ord_mem y).1, (ord_mem y).2.1⟩
      · obtain ⟨_, _, _, _, _, f, y, _⟩ := l.resolve_left (by simp [sys]); exact ⟨f, (ord_mem y).1, (ord_mem y).2.1⟩
    obtain ⟨f, mf, nf⟩ := this
    have s1 := List.mem_of_getElem? x1; have s2 := List.mem_of_getElem? x2; have s3 := List.mem_of_getElem? x3
    refine four (t := g) (a := e1) (b := e2) (c := e3) (d := f) ?_ (by simp [m1, m2, m3, mf])
    have p1 : e1 ≠ e2 := by rintro rfl; exact n (Fin.ext (nodup_idx sn x1 x2))
    have p2 : e2 ≠ e3 := by rintro rfl; exact n' (Fin.ext (nodup_idx sn x2 x3))
    have p3 : e1 ≠ e3 := by rintro rfl; exact n'' (Fin.ext (nodup_idx sn x1 x3))
    simp [p1, p2, p3, ne_col s1 nf, ne_col s2 nf, ne_col s3 nf]
  host2 := by
    intro g h c d i j hg hh n a b a' b'
    obtain ⟨_, e, x, m⟩ := at_iff.1 a
    obtain ⟨_, f, y, k⟩ := at_iff.1 b
    obtain ⟨_, e', x', m'⟩ := at_iff.1 a'
    obtain ⟨_, f', y', k'⟩ := at_iff.1 b'
    rw [x] at x'; cases x'; rw [y] at y'; cases y'
    exact Host.host2 (H.tri _ hg) (H.tri _ hh) (by rintro rfl; exact n (Fin.ext (nodup_idx sn x y))) m k m' k'
  host3 := by
    intro g h k c d e i j l hg hh hk n n' n'' a1 a2 b1 b2 c1 c2 gh _ _
    obtain ⟨_, e1, x1, m1⟩ := at_iff.1 a1
    obtain ⟨_, e2, x2, m2⟩ := at_iff.1 a2
    obtain ⟨_, _, y2, k2⟩ := at_iff.1 b1
    obtain ⟨_, e3, x3, k3⟩ := at_iff.1 b2
    obtain ⟨_, _, y1, l1⟩ := at_iff.1 c1
    obtain ⟨_, _, y3, l3⟩ := at_iff.1 c2
    rw [x2] at y2; cases y2; rw [x1] at y1; cases y1; rw [x3] at y3; cases y3
    have p1 : e1 ≠ e2 := by rintro rfl; exact n (Fin.ext (nodup_idx sn x1 x2))
    have p2 : e2 ≠ e3 := by rintro rfl; exact n' (Fin.ext (nodup_idx sn x2 x3))
    have p3 : e1 ≠ e3 := by rintro rfl; exact n'' (Fin.ext (nodup_idx sn x1 x3))
    exact Host.host3 H.k4 (H.tri _ hg) (H.tri _ hh) (H.tri _ hk) p1 p2 p3 m1 m2 k2 k3 l1 l3 gh

/-! ### Packings and covers -/

/-- Pairwise edge-disjoint members of `F`. -/
def Packing (F : List (Tri n)) (I : List (Tri n)) : Prop :=
  I.Nodup ∧ (∀ t ∈ I, t ∈ F) ∧ I.Pairwise fun t t' => ∀ e ∈ edges t, e ∉ edges t'
/-- Host edges meeting all members of `F`. -/
def Cover (G : Graph n) (F : List (Tri n)) (Q : List (Edge n)) : Prop :=
  (∀ e ∈ Q, IsEdge G e) ∧ ∀ t ∈ F, ∃ e ∈ Q, e ∈ edges t

def IsMax {α : Type _} (P : List α → Prop) (k : Nat) : Prop := (∃ l, P l ∧ l.length = k) ∧ ∀ l, P l → l.length ≤ k
def IsMin {α : Type _} (P : List α → Prop) (k : Nat) : Prop := (∃ l, P l ∧ l.length = k) ∧ ∀ l, P l → k ≤ l.length

theorem edge_of_tri {t : Tri n} (h : IsTri G t) {e} (he : e ∈ edges t) : IsEdge G e := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨h1, h3⟩
  · exact ⟨Fin.lt_trans h1 h2, h4⟩
  · exact ⟨h2, h5⟩

/-- Triangles sharing a host edge conflict in the system. -/
theorem cf_of_share (H : Hyp G F S) {t t' : Tri n} (ht : t ∈ F) (ht' : t' ∈ F) (ne : t ≠ t') {e : Edge n}
    (m : e ∈ edges t) (m' : e ∈ edges t') : Cf (sys F S) t t' := by
  rcases Classical.em (e ∈ S) with h | h
  · obtain ⟨i, hi, x⟩ := List.getElem_of_mem h
    have x : S[i]? = some e := by rw [List.getElem?_eq_getElem hi, x]
    have := H.five
    exact .inl ⟨⟨i, by omega⟩, 0, 0, at_iff.2 ⟨rfl, e, x, m⟩, at_iff.2 ⟨rfl, e, x, m'⟩⟩
  · have m2 : mult F e = 2 := Nat.le_antisymm (H.two e h) (two_of_mult ht ht' m m' ne)
    have get : ∀ u ∈ F, e ∈ edges u → ∃ s, (ord F S u)[idx s]? = some e := by
      intro u hu mu
      obtain ⟨i, hi, x⟩ := List.getElem_of_mem (show e ∈ ord F S u by simp [ord, mu, h, m2])
      have := H.most u hu
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact ⟨false, by rw [idx, List.getElem?_eq_getElem hi, x]⟩
      · exact ⟨true, by rw [idx, List.getElem?_eq_getElem hi, x]⟩
    obtain ⟨s, x⟩ := get t ht m
    obtain ⟨r, y⟩ := get t' ht' m'
    exact .inr ⟨s, r, ht, ht', ne, e, x, y⟩

theorem ind_packing (H : Hyp G F S) {I} (h : Ind (sys F S) I) : Packing F I := by
  refine ⟨h.1, h.2.1, (h.1.and h.2.2).imp_of_mem ?_⟩
  rintro t t' ht ht' ⟨ne, nc⟩ e m m'
  exact nc (cf_of_share H (h.2.1 t ht) (h.2.1 t' ht') ne m m')

theorem cvr_cover (H : Hyp G F S) {Q} (h : Cvr (sys F S) Q) : ∃ Q', Cover G F Q' ∧ Q'.length ≤ Q.length := by
  classical
  let good (q : Rs (Tri n)) (e : Edge n) : Prop := ∀ t ∈ F, q.Cov (sys F S) t → e ∈ edges t
  have ex : ∀ q ∈ Q.filter (fun q => ∃ t ∈ F, q.Cov (sys F S) t), ∃ e, IsEdge G e ∧ good q e := by
    intro q hq
    simp only [List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨hq, t, ht, c⟩ := hq
    cases q with
    | col k =>
      obtain ⟨p, c⟩ := c
      obtain ⟨_, e, x, m⟩ := at_iff.1 c
      refine ⟨e, edge_of_tri (H.tri t ht) m, fun t' _ c' => ?_⟩
      obtain ⟨p, c'⟩ := c'
      obtain ⟨_, e', x', m'⟩ := at_iff.1 c'
      rw [x] at x'; cases x'; exact m'
    | lk g s h' r =>
      obtain ⟨hg, _, _, e, x, y⟩ := h.1 _ hq
      refine ⟨e, edge_of_tri (H.tri g hg) (ord_mem x).1, fun t' _ c' => ?_⟩
      rcases c' with rfl | rfl
      · exact (ord_mem x).1
      · exact (ord_mem y).1
    | one g =>
      cases c
      exact ⟨(t.1, t.2.1), edge_of_tri (H.tri t ht) (by simp [edges]), fun t' _ c' => by cases c'; simp [edges]⟩
  obtain ⟨Q', l, h1, h2⟩ := choose_list ex
  refine ⟨Q', ⟨fun e he => ?_, fun t ht => ?_⟩, by rw [l]; exact List.length_filter_le _ _⟩
  · obtain ⟨_, _, k, _⟩ := h1 e he; exact k
  · obtain ⟨q, hq, c⟩ := h.2 t ht
    obtain ⟨e, he, _, g⟩ := h2 q (by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hq, t, ht, c⟩)
    exact ⟨e, he, g t ht c⟩

end Tuza.Host
