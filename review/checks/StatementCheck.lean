/-
Referee check of the Lean definitions, separate from the build. After lean/build.sh, in review/lean:
  LEAN_PATH=. lean ../checks/StatementCheck.lean
`restated` writes out every hypothesis from the manuscript with no project definition and derives it from the theorem.
-/
import Sharp
open Tuza Tuza.Host
def mkG (n) (E : List (Fin n × Fin n)) (h : ∀ a, ¬ ((a,a) ∈ E)) : Graph n :=
 ⟨fun a b => (a,b) ∈ E ∨ (b,a) ∈ E, fun h => h.symm, fun {a} k => h a (k.elim id id)⟩
-- K4 is rejected
def k4 := mkG 4 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] (by decide)
example : ¬ K4Free k4 := fun h => h 0 1 2 3 (by simp [k4,mkG]) (by simp [k4,mkG]) (by simp [k4,mkG]) (by simp [k4,mkG]) (by simp [k4,mkG]) (by simp [k4,mkG])
-- the five-wheel is rejected
def w5 := mkG 6 [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(2,3),(3,4),(4,5),(1,5)] (by decide)
example : ¬ W5Free w5 := fun h => h 0 1 2 3 4 5 (by decide) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG]) (by simp [w5,mkG])
-- multiplicity counts all members, and condition (2) counts exactly the multiplicity-two edges
example : mult [((0:Fin 5),(1:Fin 5),(2:Fin 5)),(0,1,3),(0,1,4)] (0,1) = 3 := by decide
example : ord [((0:Fin 5),(1:Fin 5),(2:Fin 5)),(0,1,3),(0,1,4)] [] (0,1,2) = [] := by decide
example : ord [((0:Fin 5),(1:Fin 5),(2:Fin 5)),(0,1,3)] [] (0,1,2) = [(0,1)] := by decide
example : ord [((0:Fin 5),(1:Fin 5),(2:Fin 5)),(0,1,3)] [(0,1)] (0,1,2) = [] := by decide
-- fresh restatement with every definition of the hypotheses and optima written out
theorem restated (n : Nat) (A : Fin n → Fin n → Prop) (sy : ∀ a b, A a b → A b a) (ir : ∀ a, ¬ A a a)
  (noK4 : ¬ ∃ a b c d, A a b ∧ A a c ∧ A a d ∧ A b c ∧ A b d ∧ A c d)
  (noW5 : ¬ ∃ h a b c d e, a ≠ c ∧ a ≠ d ∧ b ≠ d ∧ b ≠ e ∧ c ≠ e ∧ A h a ∧ A h b ∧ A h c ∧ A h d ∧ A h e ∧
     A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e a)
  (F : List (Fin n × Fin n × Fin n)) (nd : F.Nodup)
  (tri : ∀ a b c, (a,b,c) ∈ F → a < b ∧ b < c ∧ A a b ∧ A a c ∧ A b c)
  (S : List (Fin n × Fin n)) (five : S.length ≤ 5)
  (one : ∀ a b, (a,b) ∉ S → (F.filter fun t => (a,b) = (t.1,t.2.1) ∨ (a,b) = (t.1,t.2.2) ∨ (a,b) = (t.2.1,t.2.2)).length ≤ 2)
  (two : ∀ a b c, (a,b,c) ∈ F → ∃ e ∈ [(a,b),(a,c),(b,c)], e ∈ S ∨
     (F.filter fun t => e = (t.1,t.2.1) ∨ e = (t.1,t.2.2) ∨ e = (t.2.1,t.2.2)).length ≠ 2) :
  ∃ ν τ, IsMax (Packing F) ν ∧ IsMin (Cover ⟨A, @(sy), @(ir)⟩ F) τ ∧ Transfer F ν τ ∧ 3*τ ≤ 4*ν := by
  have m : ∀ e, mult F e = (F.filter fun t => e = (t.1,t.2.1) ∨ e = (t.1,t.2.2) ∨ e = (t.2.1,t.2.2)).length := by
    intro e; rw [mult, List.countP_eq_length_filter]; congr 1; apply List.filter_congr; intro t _; simp [edges]
  have H : Hyp ⟨A, @(sy), @(ir)⟩ F S := by
    refine ⟨fun a b c d h1 h2 h3 h4 h5 h6 => noK4 ⟨a,b,c,d,h1,h2,h3,h4,h5,h6⟩, ?_, nd, fun t ht => tri _ _ _ ht, five,
      fun e he => by rw [m]; exact one e.1 e.2 he, ?_⟩
    · intro h a b c d e nn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp at nn
      exact noW5 ⟨h,a,b,c,d,e, by grind, by grind, by grind, by grind, by grind, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    · intro t ht
      obtain ⟨e, he, h⟩ := two t.1 t.2.1 t.2.2 ht
      rw [← m] at h
      have : (ord F S t).length < (edges t).length := by
        unfold ord; rw [List.length_filter_lt_length_iff_exists]
        exact ⟨e, he, by simp; grind⟩
      simp [edges] at this; omega
  obtain ⟨ν, hν⟩ := nu_exists F
  obtain ⟨τ, hτ⟩ := tau_exists H.tri
  exact ⟨ν, τ, hν, hτ, five_exceptional_edges H hν hτ, (five_exceptional_edges H hν hτ).ratio⟩
#print axioms restated
