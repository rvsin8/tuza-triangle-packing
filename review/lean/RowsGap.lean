/- An extension of the paper's finite lemma: Lemma 5 (gap one) for `a = 1,2,3,4`, proved on
groups directly. This replaces the manuscript's appeal to the strong perfect graph theorem.
(`a = 0` is trivial, and `t ≤ 5` leaves no other case.) -/
import Gap124
import Gap3
namespace Tuza
universe u

/-- Gap one: packing at most `a` and cover at least `a+1`, `1 ≤ a ≤ 4`, give a witnessed odd
cycle on at most `2a+1` groups. -/
theorem gap_one {G : Type u} (M : Sys G) (a : Nat) (h1 : 1 ≤ a) (h4 : a ≤ 4)
    (hp : PackLE M a) (hq : CoverGE M (a+1)) :
    ∃ k x, k % 2 = 1 ∧ k ≤ 2*a+1 ∧ WCycle M k x := by
  have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨s, hs, R⟩ := conclude (by decide) gap1.root M hp hq
    simp only [gg1, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs; obtain ⟨x, hx⟩ := R; exact ⟨_, x, by decide, by decide, hx⟩
  · obtain ⟨s, hs, R⟩ := conclude (by decide) gap2.root M hp hq
    simp only [gg2, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> (obtain ⟨x, hx⟩ := R; exact ⟨_, x, by decide, by decide, hx⟩)
  · obtain ⟨s, hs, R⟩ := conclude (by decide) gap3.root M hp hq
    simp only [gg3, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> (obtain ⟨x, hx⟩ := R; exact ⟨_, x, by decide, by decide, hx⟩)
  · obtain ⟨s, hs, R⟩ := conclude (by decide) gap4.root M hp hq
    simp only [gg4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      (obtain ⟨x, hx⟩ := R; exact ⟨_, x, by decide, by decide, hx⟩)

end Tuza
#print axioms Tuza.gap_one
