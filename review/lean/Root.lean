/-
The graph `P` of Theorem 1: a disjoint union of isolated edges and odd cycles, with matching and
vertex-cover numbers defined on its vertices and edges and then computed.
-/
import Terminal
namespace Tuza.Root

/-- `P K` has one component for every entry of `K`: an isolated edge for the entry `1`, a cycle of
length `k` for an entry `k ≥ 3`. The edges of component `i` are `(i, 0), …, (i, k-1)`. -/
def IsE (K : List Nat) (e : Nat × Nat) : Prop := ∃ k, K[e.1]? = some k ∧ e.2 < k

/-- The two ends of an edge: `(i,j)` and `(i,j+1)`, cyclically on a cycle. -/
def fst (e : Nat × Nat) : Nat × Nat := e
def snd (K : List Nat) (e : Nat × Nat) : Nat × Nat :=
  (e.1, if K.getD e.1 0 = 1 then 1 else (e.2 + 1) % K.getD e.1 0)

/-- Two edges meet if they have a common end. -/
def Meet (K : List Nat) (e f : Nat × Nat) : Prop :=
  fst e = fst f ∨ fst e = snd K f ∨ snd K e = fst f ∨ snd K e = snd K f

def Matching (K : List Nat) (M : List (Nat × Nat)) : Prop :=
  M.Nodup ∧ (∀ e ∈ M, IsE K e) ∧ M.Pairwise fun e f => ¬ Meet K e f
def VCover (K : List Nat) (Q : List (Nat × Nat)) : Prop :=
  ∀ e, IsE K e → fst e ∈ Q ∨ snd K e ∈ Q

/-- Only isolated edges and odd cycles. -/
def Good (K : List Nat) : Prop := ∀ k ∈ K, k = 1 ∨ (3 ≤ k ∧ k % 2 = 1)

/-- A cycle of length `2j+1` has matching number `j`, an isolated edge has `1`. -/
def mv (k : Nat) : Nat := if k = 1 then 1 else k / 2
def cv (k : Nat) : Nat := (k + 1) / 2

theorem sum_index (f : Nat → Nat) (K : List Nat) :
    (K.map f).sum = ((List.range K.length).map fun i => f (K.getD i 0)).sum := by
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp at h1
  simp [List.getD, List.getElem?_eq_getElem h1]

open Classical in
theorem split_len {α : Type _} (f : α → Nat) (N : Nat) : ∀ l : List α, (∀ a ∈ l, f a < N) →
    l.length = ((List.range N).map fun i => (l.filter fun a => f a = i).length).sum := by
  intro l
  induction l with
  | nil =>
    intro _
    have z : ∀ R : List Nat, (R.map fun i => (([] : List α).filter fun a => f a = i).length).sum = 0 := by
      intro R; induction R with
      | nil => rfl
      | cons r R ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    exact (z _).symm
  | cons a l ih =>
    intro h
    have h1 := ih fun b hb => h b (by simp [hb])
    have h2 : ∀ (R : List Nat), R.Nodup → ((R.map fun i => ((a :: l).filter fun a => f a = i).length).sum =
        (R.map fun i => (l.filter fun a => f a = i).length).sum + if f a ∈ R then 1 else 0) := by
      intro R nd
      induction R with
      | nil => simp
      | cons r R ih =>
        obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
        have := ih n2
        simp only [List.map_cons, List.sum_cons, this, List.mem_cons]
        rcases Classical.em (f a = r) with e | e
        · subst e; simp [n1]; omega
        · simp [e]; omega
    rw [h2 _ List.nodup_range, ← h1]
    simp [h a (by simp)]

theorem split_len_le {α : Type _} (f : α → Nat) (N : Nat) (l : List α) :
    ((List.range N).map fun i => (l.filter fun a => f a = i).length).sum ≤ l.length := by
  have h := split_len f N (l.filter fun a => f a < N) (by simp)
  have e : ((List.range N).map fun i => ((l.filter fun a => f a < N).filter fun a => f a = i).length) =
      (List.range N).map fun i => (l.filter fun a => f a = i).length := by
    refine List.map_congr_left fun i hi => ?_
    have hi : i < N := by simpa using hi
    rw [List.filter_filter]; congr 1
    refine List.filter_congr fun a _ => ?_
    by_cases h : f a = i <;> simp [h, hi]
  rw [e] at h; rw [← h]; exact List.length_filter_le _ _

theorem sum_mono {l : List Nat} {f g : Nat → Nat} (h : ∀ i ∈ l, f i ≤ g i) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp); have := ih fun i hi => h i (by simp [hi])
    simp only [List.map_cons, List.sum_cons]; omega

variable {K : List Nat}

theorem isE_iff {i j : Nat} : IsE K (i, j) ↔ i < K.length ∧ j < K.getD i 0 := by
  unfold IsE; simp only [List.getD]
  constructor
  · rintro ⟨k, h, l⟩
    obtain ⟨h', _⟩ := List.getElem?_eq_some_iff.1 h
    exact ⟨h', by rw [h]; exact l⟩
  · rintro ⟨h, l⟩
    rw [List.getElem?_eq_getElem h] at l
    exact ⟨_, List.getElem?_eq_getElem h, l⟩

theorem good_at (g : Good K) {i} (h : i < K.length) : K.getD i 0 = 1 ∨ (3 ≤ K.getD i 0 ∧ K.getD i 0 % 2 = 1) := by
  have := g K[i] (List.getElem_mem h)
  simpa [List.getD, List.getElem?_eq_getElem h] using this

theorem next_eq {j k : Nat} (h : j < k) : ((j + 1) % k = j + 1 ∧ j + 1 < k) ∨ ((j + 1) % k = 0 ∧ j + 1 = k) := by
  rcases Classical.em (j + 1 < k) with h' | h'
  · exact .inl ⟨Nat.mod_eq_of_lt h', h'⟩
  · have : j + 1 = k := by omega
    exact .inr ⟨by rw [this, Nat.mod_self], this⟩

theorem matching_le (g : Good K) {M} (h : Matching K M) : M.length ≤ (K.map mv).sum := by
  classical
  rw [split_len (·.1) K.length M (fun e he => (isE_iff.1 (h.2.1 e he)).1), sum_index mv]
  refine sum_mono fun i hi => ?_
  have hi : i < K.length := by simpa using hi
  have mem : ∀ e ∈ M.filter (fun a => a.1 = i), e ∈ M ∧ e.1 = i ∧ e.2 < K.getD i 0 := by
    intro e he
    simp only [List.mem_filter, decide_eq_true_eq] at he
    exact ⟨he.1, he.2, he.2 ▸ (isE_iff.1 (h.2.1 e he.1)).2⟩
  have nd := h.1.sublist (List.filter_sublist (p := fun a => a.1 = i) (l := M))
  rcases good_at g hi with k1 | ⟨k3, ko⟩
  · have := nodup_len nd (m := [(i, 0)]) (by
      intro e he
      obtain ⟨_, a, b⟩ := mem e he
      simp only [List.mem_singleton]; exact Prod.ext a (by simp only []; omega))
    rw [k1]; exact this
  · have pw := h.2.2.sublist (List.filter_sublist (p := fun a => a.1 = i) (l := M))
    have := nodup_len (l := (M.filter fun a => a.1 = i).flatMap fun e => [e.2, (e.2+1) % K.getD i 0])
      (m := List.range (K.getD i 0)) (by
        refine nodup_flatMap.2 ⟨fun e he => ?_, pw.imp_of_mem ?_⟩
        · obtain ⟨_, _, b⟩ := mem e he
          have := next_eq b
          simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
            List.nodup_nil, and_true]
          omega
        · intro e f he hf nm m h1 h2
          obtain ⟨_, a, _⟩ := mem e he
          obtain ⟨_, a', _⟩ := mem f hf
          have k1 : K.getD i 0 ≠ 1 := by omega
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
          apply nm
          simp only [Meet, fst, snd, a, a', if_neg k1]
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact .inl (Prod.ext (a.trans a'.symm) (h1.symm.trans h2))
          · exact .inr (.inl (Prod.ext a (h1.symm.trans h2)))
          · exact .inr (.inr (.inl (Prod.ext a'.symm (h1.symm.trans h2))))
          · exact .inr (.inr (.inr (Prod.ext rfl (h1.symm.trans h2))))) (by
        intro m hm
        obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
        obtain ⟨_, _, b⟩ := mem e he
        have := next_eq b
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_range] at hm ⊢
        omega)
    have e2 : ∀ l : List (Nat × Nat), (l.flatMap fun e => [e.2, (e.2+1) % K.getD i 0]).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
    rw [e2, List.length_range] at this
    simp only [mv, if_neg (show K.getD i 0 ≠ 1 by omega)]; omega

theorem cover_ge (g : Good K) {Q} (h : VCover K Q) : (K.map cv).sum ≤ Q.length := by
  classical
  refine Nat.le_trans ?_ (split_len_le (·.1) K.length Q)
  rw [sum_index cv]
  refine sum_mono fun i hi => ?_
  have hi : i < K.length := by simpa using hi
  have hQ : ∀ j, (i, j) ∈ Q → (i, j) ∈ Q.filter fun a => a.1 = i := by intro j hj; simp [hj]
  rcases good_at g hi with k1 | ⟨k3, ko⟩
  · have := h (i, 0) (isE_iff.2 ⟨hi, by omega⟩)
    have : ∃ j, (i, j) ∈ Q := this.elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
    obtain ⟨j, hj⟩ := this
    have := List.length_pos_of_mem (hQ j hj)
    simp only [cv, k1]; omega
  · have := nodup_len (List.nodup_range (n := K.getD i 0))
      (m := (Q.filter fun a => a.1 = i).flatMap fun v => [v.2, if v.2 = 0 then K.getD i 0 - 1 else v.2 - 1]) (by
      intro j hj
      have hj : j < K.getD i 0 := by simpa using hj
      rcases h (i, j) (isE_iff.2 ⟨hi, hj⟩) with h | h
      · exact List.mem_flatMap.2 ⟨_, hQ _ h, by simp⟩
      · simp only [snd, if_neg (show K.getD i 0 ≠ 1 by omega)] at h
        refine List.mem_flatMap.2 ⟨_, hQ _ h, ?_⟩
        have := next_eq hj
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        right; split <;> omega)
    have e2 : ∀ l : List (Nat × Nat), (l.flatMap fun v => [v.2, if v.2 = 0 then K.getD i 0 - 1 else v.2 - 1]).length = 2 * l.length := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_nil]; omega
    rw [e2, List.length_range] at this
    simp only [cv]; omega

theorem blocks_len (f : Nat → Nat) (N : Nat) :
    ((List.range N).flatMap fun i => (List.range (f i)).map fun a => (i, 2*a)).length = ((List.range N).map f).sum := by
  rw [List.length_flatMap]; congr 1; refine List.map_congr_left fun i _ => by simp

theorem matching_ex (g : Good K) : ∃ M, Matching K M ∧ M.length = (K.map mv).sum := by
  refine ⟨(List.range K.length).flatMap fun i => (List.range (mv (K.getD i 0))).map fun a => (i, 2*a), ⟨?_, ?_, ?_⟩,
    by rw [blocks_len (fun i => mv (K.getD i 0)), sum_index mv]⟩
  · refine nodup_flatMap.2 ⟨fun i _ => ?_, List.nodup_range.imp ?_⟩
    · refine List.pairwise_map.2 (List.nodup_range.imp ?_)
      intro a b n e; injection e; omega
    · intro i j n m h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
      obtain ⟨_, _, e⟩ := List.mem_map.1 h2
      injection e with e; exact n e.symm
  · intro e he
    obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    have hi : i < K.length := by simpa using hi
    have ha : a < mv (K.getD i 0) := by simpa using ha
    refine isE_iff.2 ⟨hi, ?_⟩
    rcases good_at g hi with k1 | k3
    · rw [k1] at ha ⊢; simp [mv] at ha; omega
    · simp only [mv, if_neg (show K.getD i 0 ≠ 1 by omega)] at ha; omega
  · refine List.pairwise_flatMap.2 ⟨fun i hi => List.pairwise_map.2 (List.nodup_range.imp_of_mem ?_), List.nodup_range.imp ?_⟩
    · intro a b ha hb n mt
      have hi : i < K.length := by simpa using hi
      have ha : a < mv (K.getD i 0) := by simpa using ha
      have hb : b < mv (K.getD i 0) := by simpa using hb
      rcases good_at g hi with k1 | k3
      · rw [k1] at ha hb; simp [mv] at ha hb; omega
      · have n1 : K.getD i 0 ≠ 1 := by omega
        simp only [mv, if_neg n1] at ha hb
        have h1 := next_eq (show 2*a < K.getD i 0 by omega)
        have h2 := next_eq (show 2*b < K.getD i 0 by omega)
        simp only [Meet, fst, snd, if_neg n1, Prod.mk.injEq, true_and] at mt
        omega
    · intro i j n x hx y hy mt
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy
      simp only [Meet, fst, snd, Prod.mk.injEq] at mt
      rcases mt with h | h | h | h <;> exact n h.1

theorem cover_ex (g : Good K) : ∃ Q, VCover K Q ∧ Q.length = (K.map cv).sum := by
  refine ⟨(List.range K.length).flatMap fun i => (List.range (cv (K.getD i 0))).map fun a => (i, 2*a), ?_,
    by rw [blocks_len (fun i => cv (K.getD i 0)), sum_index cv]⟩
  rintro ⟨i, j⟩ h
  obtain ⟨hi, hj⟩ := isE_iff.1 h
  have mem : ∀ a, a < cv (K.getD i 0) → (i, 2*a) ∈
      (List.range K.length).flatMap fun i => (List.range (cv (K.getD i 0))).map fun a => (i, 2*a) := fun a ha =>
    List.mem_flatMap.2 ⟨i, by simpa using hi, List.mem_map.2 ⟨a, by simpa using ha, rfl⟩⟩
  unfold cv at mem
  rcases Classical.em (j % 2 = 0) with e | e
  · left; have := mem (j/2) (by omega); rwa [show 2 * (j/2) = j by omega] at this
  · right
    have gd := good_at g hi
    have n1 : K.getD i 0 ≠ 1 := by omega
    simp only [snd, if_neg n1]
    have := next_eq hj
    have l : j + 1 < K.getD i 0 := by omega
    have := mem ((j+1)/2) (by omega)
    rwa [show 2 * ((j+1)/2) = j + 1 by omega, ← Nat.mod_eq_of_lt l] at this

end Tuza.Root
