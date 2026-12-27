/-
Lemma 4 of Five.tex in the paper's terms, and a check that the hypotheses of Theorem 1 can be met:
the seven-wheel with five spokes declared exceptional, where ν = 3 and τ = 4.
-/
import FiveMain
namespace Tuza
universe u
variable {V : Type u} {X : St V}

/-- `a ≤ t`: a resource meets a group packing at most once. -/
theorem pack_le_cover {I : List V} (hI : Ind X I) (o : OK X) {Q} (hQ : Cvr X Q) : I.length ≤ Q.length := by
  classical
  have : ∀ (I : List V), I.Nodup → (∀ g ∈ I, ∀ h ∈ I, g ≠ h → ¬ Cf X g h) → ∀ Q : List (Rs V),
      (∀ r ∈ Q, r.Valid X) → (∀ g ∈ I, ∃ r ∈ Q, r.Cov X g) → I.length ≤ Q.length := by
    intro I
    induction I with
    | nil => intros; exact Nat.zero_le _
    | cons g I ih =>
      intro nd nc Q val cov
      obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
      obtain ⟨r, hr, c⟩ := cov g (by simp)
      have := ih n2 (fun a ha b hb => nc a (by simp [ha]) b (by simp [hb])) (Q.erase r)
        (fun q hq => val q (List.mem_of_mem_erase hq)) (fun h hh => by
          obtain ⟨q, hq, c'⟩ := cov h (by simp [hh])
          refine ⟨q, (List.mem_erase_of_ne ?_).2 hq, c'⟩
          rintro rfl
          have ne : g ≠ h := by rintro rfl; exact n1 hh
          refine nc g (by simp) h (by simp [hh]) ne ?_
          cases q with
          | col k => obtain ⟨p, c⟩ := c; obtain ⟨p', c'⟩ := c'; exact .inl ⟨k, p, p', c, c'⟩
          | lk x s y t =>
            have l : X.lk x s y t := val _ hq
            rcases c with rfl | rfl <;> rcases c' with rfl | rfl
            · exact (ne rfl).elim
            · exact .inr ⟨_, _, l⟩
            · exact .inr ⟨_, _, o.symm l⟩
            · exact (ne rfl).elim
          | one x => exact (ne (c.trans c'.symm)).elim)
      rw [List.length_erase_of_mem hr] at this
      have := List.length_pos_of_mem hr
      simp only [List.length_cons]; omega
  exact this I hI.1 (fun g hg h hh ne => hI.nc o hg hh ne) Q hQ.1 fun g hg => hQ.2 g (hI.2.1 g hg)

/-- `t ≤ 5`: the five colours cover all marked groups. -/
theorem five_cover (o : OK X) (m : ∀ g ∈ X.act, ¬ Unmarked X g) :
    Cvr X [.col 0, .col 1, .col 2, .col 3, .col 4] := by
  refine ⟨by simp [Rs.Valid], fun g hg => ?_⟩
  obtain ⟨c, h⟩ := ((o.marked g hg).resolve_left (m g hg)) 0 (Nat.zero_le _)
  refine ⟨.col c, ?_, _, h⟩
  have : ∀ c : Fin 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide
  rcases this c with rfl | rfl | rfl | rfl | rfl <;> simp

namespace Host
variable {n : Nat} {G : Graph n} {F : List (Tri n)} {S : List (Edge n)}

/-- **Lemma 4**, with compression and lifting, for the triangles of a host graph: there are valid
groups `Y`, a baseline `M` and a number `h` of extracted cycles such that `M + a ≤ ν` for every group
packing, `τ ≤ M + h + t` for every group cover, `a ≤ t`, some cover has five resources, and
vertex-disjoint cycles of `Y` lift to vertex-disjoint odd cycles of labels, together with `h` further
ones. `cost` is `(length - 1)/2` summed over cycles plus the traversed even intervals; for labels
there are none. `base Y` counts the even intervals inside groups, so the lifted cycles cost at most
the group cost plus `M - base Y`. -/
theorem lemma4 (H : Hyp G F S) (sn : S.Nodup) {ν τ : Nat} (hν : IsMax (Packing F) ν)
    (hτ : IsMin (Cover G F) τ) : ∃ (Y : St (Tri n)) (M h : Nat), OK Y ∧ (∀ g ∈ Y.act, ¬ Unmarked Y g) ∧
      (∀ I, Ind Y I → M + I.length ≤ ν) ∧ (∀ Q, Cvr Y Q → τ ≤ M + h + Q.length) ∧
      (∀ I Q, Ind Y I → Cvr Y Q → I.length ≤ Q.length) ∧ (∃ Q, Cvr Y Q ∧ Q.length = 5) ∧
      ∀ Cs, Sol Y Cs → ∃ Cs', Sol (sys F S) Cs' ∧ Cs'.length = Cs.length + h ∧
        cost Cs' + base Y ≤ cost Cs + M := by
  obtain ⟨Y, M, h, R, o, m⟩ := reduce _ _ (sys_ok H sn) (Nat.le_refl _)
  refine ⟨Y, M, h, o, m, fun I hI => ?_, fun Q hQ => ?_, fun I Q hI hQ => pack_le_cover hI o hQ,
    ⟨_, five_cover o m, rfl⟩, fun Cs hS => ?_⟩
  · obtain ⟨J, hJ, e⟩ := R.pack I hI
    have := hν.2 J (ind_packing H hJ); omega
  · obtain ⟨Q', hQ', e⟩ := R.cover Q hQ
    obtain ⟨Q'', hQ'', e'⟩ := cvr_cover H hQ'
    have := hτ.2 Q'' hQ''; omega
  · obtain ⟨Cs', a, b, c⟩ := R.lift Cs hS
    have b0 : base (sys F S) = 0 := by
      have : ∀ l : List (Tri n), (l.map (sys F S).len).sum = 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
      exact this _
    exact ⟨Cs', a, b, by omega⟩

/-! ### The seven-wheel -/

/-- Hub `0`, rim `1, …, 7`. -/
def adj7 (a b : Fin 8) : Bool :=
  a != b && (a == 0 || b == 0 || a.val + 1 == b.val || b.val + 1 == a.val ||
    (a == 1 && b == 7) || (a == 7 && b == 1))

def wheel : Graph 8 where
  Adj a b := adj7 a b = true
  symm {a b} := by revert a b; decide
  irrefl {a} := by revert a; decide

def rim : List (Tri 8) := [(0,1,2), (0,2,3), (0,3,4), (0,4,5), (0,5,6), (0,6,7), (0,1,7)]
def spokes5 : List (Edge 8) := [(0,1), (0,2), (0,4), (0,5), (0,6)]

theorem wheel_k4 : K4Free wheel := by
  have : ∀ a b, adj7 a b = true → ∀ c, adj7 a c = true → adj7 b c = true → ∀ d, adj7 a d = true →
      adj7 b d = true → adj7 c d = true → False := by decide +kernel
  exact fun a b c d h1 h2 h3 h4 h5 h6 => this a b h1 c h2 h4 d h3 h5 h6

theorem wheel_w5 : W5Free wheel := by
  have : ∀ h a, adj7 h a = true → ∀ b, adj7 h b = true → adj7 a b = true → ∀ c, adj7 h c = true →
      adj7 b c = true → ∀ d, adj7 h d = true → adj7 c d = true → ∀ e, adj7 h e = true →
      adj7 d e = true → adj7 e a = true → ¬ [h, a, b, c, d, e].Nodup := by decide +kernel
  exact fun h a b c d e nd h1 h2 h3 h4 h5 r1 r2 r3 r4 r5 => this h a h1 b h2 r1 c h3 r2 d h4 r3 e h5 r4 r5 nd

/-- The hypotheses of Theorem 1 hold with five exceptional edges. -/
theorem wheel_hyp : Hyp wheel rim spokes5 where
  k4 := wheel_k4
  w5 := wheel_w5
  nd := by decide
  tri := by unfold IsTri; show ∀ t ∈ rim, t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ adj7 t.1 t.2.1 = true ∧
              adj7 t.1 t.2.2 = true ∧ adj7 t.2.1 t.2.2 = true; decide
  five := by decide
  two := by
    have : ∀ a b : Fin 8, mult rim (a, b) ≤ 2 := by decide +kernel
    exact fun e _ => this e.1 e.2
  most := by decide +kernel

theorem wheel_nu : IsMax (Packing rim) 3 := by
  refine ⟨⟨[(0,1,2), (0,3,4), (0,5,6)], ⟨by decide, by decide, by decide⟩, rfl⟩, fun I h => ?_⟩
  have := nodup_len (l := I.flatMap fun t => (edges t).filter fun e => e.1 = 0)
    (m := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)]) (by
      refine nodup_flatMap.2 ⟨fun t ht => (edges_nodup (wheel_hyp.tri t (h.2.1 t ht))).sublist List.filter_sublist,
        h.2.2.imp fun d e he he' => d e (List.mem_filter.1 he).1 (List.mem_filter.1 he').1⟩) (by
      intro e he
      obtain ⟨t, ht, he⟩ := List.mem_flatMap.1 he
      have : ∀ t ∈ rim, ∀ e ∈ (edges t).filter fun e => e.1 = 0,
        e ∈ [((0 : Fin 8),(1 : Fin 8)),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7)] := by decide
      exact this t (h.2.1 t ht) e he)
  have two : ∀ t ∈ rim, ((edges t).filter fun e => e.1 = 0).length = 2 := by decide
  have len : ∀ I : List (Tri 8), (∀ t ∈ I, t ∈ rim) →
      (I.flatMap fun t => (edges t).filter fun e => e.1 = 0).length = 2 * I.length := by
    intro I hI
    induction I with
    | nil => rfl
    | cons t I ih =>
      rw [List.flatMap_cons, List.length_append, two t (hI t (by simp)), ih fun u hu => hI u (by simp [hu]), List.length_cons]
      omega
  rw [len I h.2.1] at this
  simp only [List.length_cons, List.length_nil] at this; omega

theorem wheel_tau : IsMin (Cover wheel rim) 4 := by
  refine ⟨⟨[(0,1), (0,3), (0,5), (0,7)], ⟨?_, by decide⟩, rfl⟩, fun Q h => ?_⟩
  · unfold IsEdge; show ∀ e ∈ [((0 : Fin 8),(1 : Fin 8)), (0,3), (0,5), (0,7)], e.1 < e.2 ∧ adj7 e.1 e.2 = true; decide
  · have m2 : ∀ a b : Fin 8, (rim.filter fun t => (a, b) ∈ edges t).length ≤ 2 := by decide +kernel
    have := nodup_len (l := rim) (by decide) (m := Q.flatMap fun e => rim.filter fun t => e ∈ edges t) (by
      intro t ht
      obtain ⟨e, he, m⟩ := h.2 t ht
      exact List.mem_flatMap.2 ⟨e, he, List.mem_filter.2 ⟨ht, by simpa using m⟩⟩)
    have len : ∀ Q : List (Edge 8), (Q.flatMap fun e => rim.filter fun t => e ∈ edges t).length ≤ 2 * Q.length := by
      intro Q; induction Q with
      | nil => simp
      | cons e Q ih =>
        have h2 : (rim.filter fun t => e ∈ edges t).length ≤ 2 := m2 e.1 e.2
        rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := len Q
    have : rim.length = 7 := rfl
    omega

/-- Theorem 1 applied where `τ ≠ ν`: its conclusion has to contain a cycle of length seven. -/
theorem wheel_transfer : Transfer rim 3 4 := five_exceptional_edges wheel_hyp wheel_nu wheel_tau

end Host
end Tuza
#print axioms Tuza.Host.lemma4
#print axioms Tuza.Host.wheel_transfer
