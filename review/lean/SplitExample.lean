/- The hypotheses of the split lemma can be met: ten groups, one for each triple of colours, each a
chain of three marks with one colour per mark, and no links. So `split_lemma` is not vacuous. -/
import SplitMain
namespace Tuza

def trip (g : Fin 10) : Fin 5 × Fin 5 × Fin 5 :=
  match g with
  | 0 => (0,1,2) | 1 => (0,1,3) | 2 => (0,1,4) | 3 => (0,2,3) | 4 => (0,2,4)
  | 5 => (0,3,4) | 6 => (1,2,3) | 7 => (1,2,4) | 8 => (1,3,4) | 9 => (2,3,4)

def tripAt (g : Fin 10) (c : Fin 5) : Option Nat :=
  if c = (trip g).1 then some 0 else if c = (trip g).2.1 then some 1 else
  if c = (trip g).2.2 then some 2 else none

theorem tripAt_le : ∀ g c, ∀ i ∈ tripAt g c, i ≤ 2 := by decide
theorem tripAt_inj : ∀ g c d, c ≠ d → tripAt g c = tripAt g d → tripAt g c = none := by decide

def tenChains : Chains (Fin 10) where
  len _ := 2
  at_ := tripAt
  lk _ _ _ _ := False
  pos_le h := tripAt_le _ _ _ h
  marked := by
    have : ∀ g : Fin 10, ∀ i : Fin 3, ∃ c, tripAt g c = some i.val := by decide
    intro g i hi; exact this g ⟨i, by omega⟩
  symm h := h
  noself h := h
  one h := h.elim
  deg2 n a b := by have := tripAt_inj _ _ _ n (a.trans b.symm); simp [a] at this
  deg3 n _ _ a b := by have := tripAt_inj _ _ _ n (a.trans b.symm); simp [a] at this
  host2 n a b := by have := tripAt_inj _ _ _ n (a.trans b.symm); simp [a] at this
  host3 n _ _ a b := by have := tripAt_inj _ _ _ n (a.trans b.symm); simp [a] at this

theorem ten_pack : PackLE tenChains.toSys 1 := by
  have key : ∀ x y : Fin 10, ∃ c, (tripAt x c).isSome = true ∧ (tripAt y c).isSome = true := by decide
  intro l _ pw
  match l, pw with
  | [], _ => simp
  | [_], _ => simp
  | x :: y :: _, pw =>
    obtain ⟨c, h⟩ := key x y
    exact ((List.pairwise_cons.1 pw).1 y (by simp) (.inl ⟨c, h⟩)).elim

/-- Which groups a colour (`< 5`) or a single group (`5 + g`) covers. -/
def cov (r : Fin 15) (g : Fin 10) : Bool :=
  if h : r.val < 5 then (tripAt g ⟨r, h⟩).isSome else r.val == 5 + g.val

theorem ten_cover : CoverGE tenChains.toSys 3 := by
  have key : ∀ r s : Fin 15, ∃ g, cov r g = false ∧ cov s g = false := by decide
  have code : ∀ r : Res (Fin 10), r.Valid tenChains.toSys →
      ∃ k : Fin 15, ∀ g, r.Covers tenChains.toSys g → cov k g = true := by
    intro r v
    cases r with
    | col c =>
      refine ⟨⟨c.val, by omega⟩, fun g h => ?_⟩
      simp only [cov, c.isLt, dif_pos]; exact h
    | link x y => obtain ⟨_, _, h⟩ := v; exact h.elim
    | one x =>
      refine ⟨⟨5 + x.val, by omega⟩, fun g h => ?_⟩
      have : ¬ 5 + x.val < 5 := by omega
      cases h; simp [cov, this]
  intro rs val all
  apply Classical.byContradiction
  intro lt
  match rs, val, all, lt with
  | [], _, all, _ => obtain ⟨r, h, _⟩ := all 0; cases h
  | [r], val, all, _ =>
    obtain ⟨k, hk⟩ := code r (val r (by simp))
    obtain ⟨g, a, _⟩ := key k k
    obtain ⟨r', m, c⟩ := all g
    simp only [List.mem_singleton] at m; subst m
    rw [hk g c] at a; cases a
  | [r, s], val, all, _ =>
    obtain ⟨k, hk⟩ := code r (val r (by simp))
    obtain ⟨l, hl⟩ := code s (val s (by simp))
    obtain ⟨g, a, b⟩ := key k l
    obtain ⟨r', m, c⟩ := all g
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [hk g c] at a; cases a
    · rw [hl g c] at b; cases b
  | _ :: _ :: _ :: _, _, _, lt => simp at lt

/-- The hypotheses hold for this system, so the lemma has content. -/
theorem ten_split : Split tenChains := split_lemma tenChains ten_pack ten_cover

end Tuza
#print axioms Tuza.ten_split
