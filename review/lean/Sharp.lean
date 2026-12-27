/-
Sharpness of Theorem 1 of Five.tex, in the definitions of the positive part: the 23 triangles of
Table 3 satisfy every hypothesis with six exceptional edges, and no finite simple graph `P`
transfers their optima `ν = 10`, `τ = 12`.
-/
import SimpleRoot
import SectionThree
import Obstruction
namespace Tuza.Host
open Tuza Root

/-- The 23 labels of Table 3. -/
def F23 : List (Tri 15) :=
  [(0,1,2), (0,2,6), (2,6,14), (2,13,14), (12,13,14), (9,12,13), (7,9,12), (7,8,9), (1,8,9),
   (1,9,11), (6,9,11), (5,6,11), (4,5,6), (3,4,6), (0,3,6), (0,1,3), (1,3,8), (3,7,8), (3,4,7),
   (4,5,7), (5,7,10), (2,7,10), (1,2,10)]
/-- The six repeated red edges. -/
def S6 : List (Edge 15) := [(0,1), (0,6), (1,8), (3,4), (4,5), (7,8)]

/-- The union of the edges of the 23 triangles. -/
def adj23 (a b : Fin 15) : Bool := F23.any fun t => (edges t).contains (a, b) || (edges t).contains (b, a)

/-- The host of Table 3. -/
def host23 : Graph 15 where
  Adj a b := adj23 a b = true
  symm {a b} h := by
    have : ∀ a b, adj23 a b = true → adj23 b a = true := by decide +kernel
    exact this a b h
  irrefl {a} := by
    have : ∀ a, ¬ adj23 a a = true := by decide +kernel
    exact this a

/-! ### The link to the finite data of `Obstruction.lean` -/

theorem F23_tris : F23.map (fun t => (t.1.val, t.2.1.val, t.2.2.val)) = Obstruction.tris := by decide +kernel
theorem adj_hnbs : ∀ a b : Fin 15, adj23 a b = true ↔ b.val ∈ Obstruction.hnbs.getD a.val [] := by decide +kernel

theorem host23_k4 : K4Free host23 := by
  intro a b c d ab ac ad bc bd cd
  have t : ∀ {x y : Fin 15}, host23.Adj x y → y.val ∈ Obstruction.hnbs.getD x.val [] := fun h => (adj_hnbs _ _).1 h
  exact Obstruction.host_K4_free a a.isLt b (t ab) c (t bc) (t ac) d (t cd) ⟨t ad, t bd⟩

theorem host23_w5 : W5Free host23 := by
  intro h a b c d e _ ha hb hc hd he ab bc cd de ea
  have t : ∀ {x y : Fin 15}, host23.Adj x y → y.val ∈ Obstruction.hnbs.getD x.val [] := fun h => (adj_hnbs _ _).1 h
  exact Obstruction.host_W5_free h h.isLt a (t ha) b (t ab) (t hb) c (t bc) (t hc) d (t cd) (t hd) e (t de) (t he)
    (t (host23.symm ea))

theorem F23_tri : ∀ t ∈ F23, IsTri host23 t := by
  show ∀ t ∈ F23, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj23 t.1 t.2.1 = true ∧ adj23 t.1 t.2.2 = true ∧
    adj23 t.2.1 t.2.2 = true
  decide +kernel

/-- The family consists of all triangles of the host. -/
theorem F23_all (t : Tri 15) : IsTri host23 t ↔ t ∈ F23 := by
  refine ⟨fun h => ?_, F23_tri t⟩
  have : ∀ a b, adj23 a b = true → a < b → ∀ c, adj23 b c = true → b < c → adj23 a c = true → (a, b, c) ∈ F23 := by
    decide +kernel
  exact this t.1 t.2.1 h.2.2.1 h.1 t.2.2 h.2.2.2.2 h.2.1 h.2.2.2.1

theorem mult23 (e : Edge 15) : mult F23 e ≤ 2 := by
  have : ∀ a b : Fin 15, mult F23 (a, b) ≤ 2 := by decide +kernel
  exact this e.1 e.2

/-- Every hypothesis of Theorem 1 holds, except that there are six exceptional edges. -/
theorem hyp23 : HypN 6 host23 F23 S6 where
  k4 := host23_k4
  w5 := host23_w5
  nd := by decide +kernel
  tri := F23_tri
  five := by decide
  two e _ := mult23 e
  most := by decide +kernel

/-- The six exceptional edges are different edges of the host. -/
theorem S6_ok : S6.Nodup ∧ ∀ e ∈ S6, IsEdge host23 e := by
  refine ⟨by decide, ?_⟩
  show ∀ e ∈ S6, e.1 < e.2 ∧ adj23 e.1 e.2 = true
  decide +kernel

/-! ### Labels as indices -/

def ix (t : Tri 15) : Nat := F23.idxOf t

theorem ix_lt : ∀ t ∈ F23, ix t < 23 := by decide +kernel
theorem ix_inj : ∀ t ∈ F23, ∀ t' ∈ F23, ix t = ix t' → t = t' := by decide +kernel
/-- The conflict lists are exactly "different triangles sharing a host edge". -/
theorem ix_adj : ∀ t ∈ F23, ∀ t' ∈ F23,
    (ix t' ∈ Obstruction.nbs.getD (ix t) [] ↔ t ≠ t' ∧ ∃ e ∈ edges t, e ∈ edges t') := by decide +kernel

theorem adj_of_share {t t' : Tri 15} (h : t ∈ F23) (h' : t' ∈ F23) (ne : t ≠ t') (s : Share t t') :
    Obstruction.Adj (ix t) (ix t') := by
  obtain ⟨e, a, b⟩ := s
  exact (ix_adj t h t' h').2 ⟨ne, e, a, b⟩

/-! ### The optima -/

theorem nu23 : IsMax (Packing F23) 10 := by
  refine ⟨⟨[(0,2,6), (2,13,14), (9,12,13), (7,8,9), (1,9,11), (5,6,11), (3,4,6), (1,3,8), (4,5,7), (1,2,10)],
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, rfl⟩, fun I h => ?_⟩
  have := Obstruction.nu_le (I.map ix) ⟨?_, ?_, ?_⟩
  · simpa using this
  · refine List.pairwise_map.2 (h.1.imp_of_mem ?_)
    intro a b ha hb n e; exact n (ix_inj a (h.2.1 a ha) b (h.2.1 b hb) e)
  · intro i hi; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi; exact ix_lt t (h.2.1 t ht)
  · intro i hi j hj a
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hj
    obtain ⟨ne, e, x, y⟩ := (ix_adj t (h.2.1 t ht) t' (h.2.1 t' ht')).1 a
    exact h.sep ht ht' ne ⟨e, x, y⟩

theorem cover_bound {n : Nat} {G : Graph n} {F : List (Tri n)} (nd : F.Nodup) (m : ∀ e, mult F e ≤ 2)
    {Q} (h : Cover G F Q) : F.length ≤ 2 * Q.length := by
  have := nodup_len nd (m := Q.flatMap fun e => F.filter fun t => e ∈ edges t) (by
    intro t ht
    obtain ⟨e, he, m⟩ := h.2 t ht
    exact List.mem_flatMap.2 ⟨e, he, List.mem_filter.2 ⟨ht, by simpa using m⟩⟩)
  refine Nat.le_trans this ?_
  clear h this
  induction Q with
  | nil => simp
  | cons e Q ih =>
    have h2 := m e
    rw [mult, List.countP_eq_length_filter] at h2
    rw [List.flatMap_cons, List.length_append, List.length_cons]; omega

theorem tau23 : IsMin (Cover host23 F23) 12 := by
  refine ⟨⟨[(0,2),(2,14),(12,13),(7,9),(1,9),(6,11),(4,6),(0,3),(3,8),(4,7),(7,10),(1,2)], ⟨?_, by decide +kernel⟩, rfl⟩,
    fun Q h => ?_⟩
  · show ∀ e ∈ [((0 : Fin 15),(2 : Fin 15)),(2,14),(12,13),(7,9),(1,9),(6,11),(4,6),(0,3),(3,8),(4,7),(7,10),(1,2)],
      e.1 < e.2 ∧ adj23 e.1 e.2 = true
    decide +kernel
  · have := cover_bound hyp23.nd mult23 h
    have : F23.length = 23 := rfl
    omega

/-! ### No simple graph transfers the optima -/

/-- No three labels pairwise conflict. -/
theorem no_triangle : ∀ i < 23, ∀ j ∈ Obstruction.nbs.getD i [], ∀ k ∈ Obstruction.nbs.getD i [], k ∉ Obstruction.nbs.getD j [] := by decide +kernel

theorem walk_of_run {l : List Nat} : ∀ {u s}, Run Obstruction.Adj u l → Obstruction.Adj (lst u l) s →
    Obstruction.Walk s u l := by
  induction l with
  | nil => intro u s _ h; exact h
  | cons w l ih => intro u s r h; exact ⟨r.1, ih r.2 h⟩

/-- **Six exceptions can prevent every labelled transfer.** -/
theorem no_simple_transfer : ¬ SimpleTransfer F23 10 12 := by
  classical
  rintro ⟨p, P, label, hν, hτ, hF, inj, meet⟩
  let L : Edge p → Nat := fun e => if h : IsEdge P e then ix (label ⟨e, h⟩) else 0
  have adj : ∀ {e f}, IsEdge P e → IsEdge P f → e ≠ f → EMeet e f → Obstruction.Adj (L e) (L f) := by
    intro e f he hf ne m
    simp only [L, he, hf, dif_pos]
    exact adj_of_share (hF _) (hF _) (fun h => ne (congrArg Subtype.val (inj _ _ h)))
      (meet ⟨e, he⟩ ⟨f, hf⟩ (fun h => ne (congrArg Subtype.val h)) m)
  have Linj : ∀ {e f}, IsEdge P e → IsEdge P f → L e = L f → e = f := by
    intro e f he hf h
    simp only [L, he, hf, dif_pos] at h
    exact congrArg Subtype.val (inj _ _ (ix_inj _ (hF _) _ (hF _) h))
  have d : MaxDeg2 P := by
    rintro v e f g he hf hg ef eg fg ⟨s, hs⟩ ⟨r, hr⟩ ⟨t, ht⟩
    have a := adj he hf ef (emeet_iff.2 ⟨s, r, hs.trans hr.symm⟩)
    have b := adj he hg eg (emeet_iff.2 ⟨s, t, hs.trans ht.symm⟩)
    have c := adj hf hg fg (emeet_iff.2 ⟨r, t, hr.trans ht.symm⟩)
    exact no_triangle _ (Obstruction.adj_lt a) _ a _ b c
  have ok := psys_ok d
  obtain ⟨Cs, S, l⟩ := odd_cycles_of_gap d hν hτ
  have two : 2 ≤ Cs.length := by omega
  -- the edges visited by the cycles are different
  have gnd : (Cs.flatten.map (·.g)).Nodup := by
    refine List.pairwise_map.2 (S.pw.imp_of_mem ?_)
    intro a b ha hb dj e
    have ha0 : a.p = 0 := Nat.le_zero.1 (S.act ok ha).2.1
    have hb0 : b.p = 0 := Nat.le_zero.1 (S.act ok hb).2.1
    refine dj _ (p_mem a) ?_
    rw [e, ha0, ← hb0]; exact p_mem b
  have isE : ∀ a ∈ Cs.flatten, IsEdge P a.g := fun a ha => psys_act.1 (S.act ok ha).1
  have rel : ∀ a b, Rel (psys P) a b → Obstruction.Adj (L a.g) (L b.g) := by
    rintro a b ⟨st, _⟩
    cases hw : a.w with
    | col c => rw [hw] at st; cases st.2.2.1
    | lk s h r =>
      rw [hw] at st
      obtain ⟨_, ⟨h1, h2, h3, h4⟩, _⟩ := st
      exact adj h1 h2 h3 (emeet_iff.2 ⟨s, r, h4⟩)
  have oc : ∀ C ∈ Cs, Obstruction.OddCycle (C.map fun a => L a.g) := by
    intro C hC
    have sub : C.Sublist Cs.flatten := List.sublist_flatten_of_mem hC
    obtain ⟨l3, lo, run⟩ := S.1 C hC
    match C, l3 with
    | a :: l, _ =>
      have r := run_map (R' := Obstruction.Adj) (fun x : Arc (Edge p) => L x.g) rel (run a)
      refine ⟨walk_of_run r.2 ?_, ?_, by simpa using lo⟩
      · rw [lst_map (fun x : Arc (Edge p) => L x.g) l a]
        exact r.1
      · show ((a :: l).map fun a => L a.g).Nodup
        have := List.pairwise_map.1 (gnd.sublist (sub.map _))
        refine List.pairwise_map.2 (this.imp_of_mem ?_)
        intro x y hx hy n h
        exact n (Linj (isE x (sub.subset hx)) (isE y (sub.subset hy)) h)
  rcases Cs with _ | ⟨C, _ | ⟨D, R⟩⟩
  · simp at two
  · simp at two
  · clear l
    obtain ⟨i, hi, hj⟩ := Obstruction.odd_cycles_meet (oc C (by simp)) (oc D (by simp))
    obtain ⟨a, ha, ea⟩ := List.mem_map.1 hi
    obtain ⟨b, hb, eb⟩ := List.mem_map.1 hj
    have e := Linj (isE a (by simp [ha])) (isE b (by simp [hb])) (ea.trans eb.symm)
    rw [List.flatten_cons, List.map_append] at gnd
    exact (List.nodup_append.1 gnd).2.2 _ (List.mem_map_of_mem ha) _
      (List.mem_map_of_mem (by simp [hb] : b ∈ (D :: R).flatten)) e

/-- The hypotheses with at most `k` exceptional edges guarantee a transfer of the optima by some
simple graph. -/
def Suffices (k : Nat) : Prop :=
  ∀ (n : Nat) (G : Graph n) (F : List (Tri n)) (S : List (Edge n)), HypN k G F S →
    ∀ ν τ, IsMax (Packing F) ν → IsMin (Cover G F) τ → SimpleTransfer F ν τ

theorem HypN.mono {k k' n : Nat} {G : Graph n} {F S} (h : k ≤ k') (H : HypN k G F S) : HypN k' G F S :=
  ⟨H.k4, H.w5, H.nd, H.tri, Nat.le_trans H.five h, H.two, H.most⟩

/-- **The constant five is best possible**, even if any simple graph is allowed as `P`. -/
theorem five_is_best_possible (k : Nat) : Suffices k ↔ k ≤ 5 := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact no_simple_transfer (h 15 host23 F23 S6 (hyp23.mono (by omega)) 10 12 nu23 tau23)
  · intro h n G F S H ν τ hν hτ
    exact (five_exceptional_edges (H.mono h) hν hτ).simple

/-- **Theorem 1 of Five.tex**, both parts. The first part gives the isolated edges and odd cycles of
length at least seven; the second gives a host, all hypotheses with six exceptional edges, and the
failure of every simple graph `P`. -/
theorem theorem_one :
    (∀ (n : Nat) (G : Graph n) (F : List (Tri n)) (S : List (Edge n)), HypN 5 G F S →
      ∃ ν τ, IsMax (Packing F) ν ∧ IsMin (Cover G F) τ ∧ Transfer F ν τ) ∧
    (∃ (n : Nat) (G : Graph n) (F : List (Tri n)) (S : List (Edge n)), HypN 6 G F S ∧
      (S.Nodup ∧ ∀ e ∈ S, IsEdge G e) ∧
      ∃ ν τ, IsMax (Packing F) ν ∧ IsMin (Cover G F) τ ∧ ¬ SimpleTransfer F ν τ) := by
  refine ⟨fun n G F S H => ?_, 15, host23, F23, S6, hyp23, S6_ok, 10, 12, nu23, tau23, no_simple_transfer⟩
  obtain ⟨ν, hν⟩ := nu_exists F
  obtain ⟨τ, hτ⟩ := tau_exists H.tri
  exact ⟨ν, τ, hν, hτ, five_exceptional_edges H hν hτ⟩

/-- No five edges are admissible exceptions for the 23 triangles. -/
theorem no_five23 (S : List (Edge 15)) : ¬ HypN 5 host23 F23 S := fun H =>
  no_simple_transfer (five_exceptional_edges H nu23 tau23).simple

/-! ### Regression tests: the refuted statement is not refuted for a trivial reason -/

/-- `SimpleTransfer` is satisfiable with a gap: the seven-wheel. -/
theorem wheel_simple : SimpleTransfer rim 3 4 := wheel_transfer.simple

/-- Near miss: without the first label, five exceptional edges are enough, so a transfer exists. -/
theorem hyp22 : HypN 5 host23 F23.tail S6.tail where
  k4 := host23_k4
  w5 := host23_w5
  nd := by decide +kernel
  tri t ht := F23_tri t (List.mem_of_mem_tail ht)
  five := by decide
  two e _ := by
    have : ∀ a b : Fin 15, mult F23.tail (a, b) ≤ 2 := by decide +kernel
    exact this e.1 e.2
  most := by decide +kernel
theorem near_miss : ∃ ν τ, IsMax (Packing F23.tail) ν ∧ IsMin (Cover host23 F23.tail) τ ∧
    SimpleTransfer F23.tail ν τ := by
  obtain ⟨ν, hν⟩ := nu_exists F23.tail
  obtain ⟨τ, hτ⟩ := tau_exists hyp22.tri
  exact ⟨ν, τ, hν, hτ, (five_exceptional_edges hyp22 hν hτ).simple⟩

/-- Each of the six listed exceptions is needed. -/
theorem six_each : ∀ e ∈ S6, ¬ HypN 6 host23 F23 (S6.erase e) := fun e he H =>
  no_five23 _ ⟨H.k4, H.w5, H.nd, H.tri, by rw [List.length_erase_of_mem he]; decide, H.two, H.most⟩

end Tuza.Host
#print axioms Tuza.Host.hyp23
#print axioms Tuza.Host.no_simple_transfer
#print axioms Tuza.Host.five_is_best_possible
#print axioms Tuza.Host.theorem_one
#print axioms Tuza.Host.no_five23
#print axioms Tuza.Host.wheel_simple
#print axioms Tuza.Host.near_miss
#print axioms Tuza.Host.six_each
