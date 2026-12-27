/- The three rows of Table 2 of Five.tex, kernel-checked (no `native_decide`). -/
import Row24
import Row35
namespace Tuza
universe u

variable {G : Type u} (M : Sys G)

/-- Row 1. Packing at most 2 and cover at least 4 give two disjoint witnessed triangles. -/
theorem table_row1 (hp : PackLE M 2) (hq : CoverGE M 4) :
    ∃ x y, WCycle M 3 x ∧ WCycle M 3 y ∧ ∀ i j, i < 3 → j < 3 → x i ≠ y j := by
  obtain ⟨s, hs, R⟩ := conclude (by decide) row24.root M hp hq
  simp only [gs24, List.mem_singleton] at hs
  subst hs; exact R

/-- Row 2. Packing at most 2 and cover at least 5 is impossible. -/
theorem table_row2 (hp : PackLE M 2) (hq : CoverGE M 5) : False := by
  obtain ⟨s, hs, _⟩ := conclude (by decide) row25.root M hp hq
  simp [gs25] at hs

/-- Row 3. Packing at most 3 and cover at least 5 give two disjoint witnessed triangles, or a
witnessed triangle and a disjoint witnessed pentagon. -/
theorem table_row3 (hp : PackLE M 3) (hq : CoverGE M 5) :
    (∃ x y, WCycle M 3 x ∧ WCycle M 3 y ∧ ∀ i j, i < 3 → j < 3 → x i ≠ y j) ∨
    (∃ x y, WCycle M 3 x ∧ WCycle M 5 y ∧ ∀ i j, i < 3 → j < 5 → x i ≠ y j) := by
  obtain ⟨s, hs, R⟩ := conclude (by decide) row35.root M hp hq
  simp only [gs35, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact .inl R
  · exact .inr R

end Tuza
#print axioms Tuza.table_row1
#print axioms Tuza.table_row2
#print axioms Tuza.table_row3
