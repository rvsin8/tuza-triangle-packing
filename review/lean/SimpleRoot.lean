/-
Theorem 1 of Five.tex allows, in its sharpness clause, an arbitrary finite simple graph `P`. Here
`P` is a `Graph p`, the same model as for the host, with its own matchings and vertex covers. The
special graphs `P K` of the positive part are shown to be such graphs.
-/
import FiveMain
namespace Tuza.Host
open Tuza Root
variable {n p : Nat}

/-- Two edges have a common end. -/
def EMeet (e f : Edge p) : Prop := e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2
/-- A matching of `P`. -/
def PMatching (P : Graph p) (M : List (Edge p)) : Prop :=
  M.Nodup ∧ (∀ e ∈ M, IsEdge P e) ∧ M.Pairwise fun e f => ¬ EMeet e f
/-- A vertex cover of `P`. -/
def PCover (P : Graph p) (Q : List (Fin p)) : Prop := ∀ e, IsEdge P e → e.1 ∈ Q ∨ e.2 ∈ Q

/-- Some finite simple graph `P`, with no further restriction, realises `ν` and `τ` as its matching
and vertex-cover numbers and has an injective labelling of its edges by members of `F` such that
meeting edges have labels sharing a host edge. -/
def SimpleTransfer (F : List (Tri n)) (ν τ : Nat) : Prop :=
  ∃ (p : Nat) (P : Graph p) (label : {e // IsEdge P e} → Tri n),
    IsMax (PMatching P) ν ∧ IsMin (PCover P) τ ∧
    (∀ e, label e ∈ F) ∧ (∀ e f, label e = label f → e = f) ∧
    ∀ e f, e ≠ f → EMeet e.1 f.1 → Share (label e) (label f)

/-! ### The graph `P K` as a simple graph on `0, …, p-1` -/

/-- Room for one component. -/
def wd (K : List Nat) : Nat := K.sum + 2
def code (K : List Nat) (v : Nat × Nat) : Nat := v.1 * wd K + v.2
def InR (K : List Nat) (v : Nat × Nat) : Prop := v.1 < K.length ∧ v.2 < wd K

theorem code_lt {K v} (h : InR K v) : code K v < K.length * wd K := by
  have : (v.1 + 1) * wd K ≤ K.length * wd K := Nat.mul_le_mul_right _ h.1
  rw [Nat.succ_mul] at this
  have := h.2; unfold code; omega

theorem code_div {K v} (h : v.2 < wd K) : (code K v / wd K, code K v % wd K) = v := by
  have w : 0 < wd K := by unfold wd; omega
  refine Prod.ext ?_ ?_
  · show (v.1 * wd K + v.2) / wd K = v.1
    rw [Nat.mul_comm, Nat.mul_add_div w, Nat.div_eq_of_lt h, Nat.add_zero]
  · show (v.1 * wd K + v.2) % wd K = v.2
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

theorem code_inj {K v w} (h : InR K v) (h' : InR K w) (e : code K v = code K w) : v = w := by
  rw [← code_div h.2, ← code_div h'.2, e]

theorem le_sum {K : List Nat} {k} (h : k ∈ K) : k ≤ K.sum := by
  induction K with
  | nil => cases h
  | cons a K ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem ends_in {K : List Nat} (g : Good K) {e} (h : IsE K e) :
    InR K (Root.fst e) ∧ InR K (snd K e) ∧ Root.fst e ≠ snd K e := by
  obtain ⟨i, j⟩ := e
  obtain ⟨hi, hj⟩ := isE_iff.1 h
  have ks : K.getD i 0 ≤ K.sum := le_sum (by
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact List.getElem_mem hi)
  have gd := good_at g hi
  have nx := next_eq hj
  refine ⟨⟨hi, by simp only [Root.fst, wd]; omega⟩, ⟨hi, ?_⟩, ?_⟩
  · simp only [snd, wd]; split <;> omega
  · simp only [Root.fst, snd, ne_eq, Prod.mk.injEq, true_and]; split <;> omega

theorem mk_ends (a b : Fin p) : ((mk a b).1 = a ∧ (mk a b).2 = b) ∨ ((mk a b).1 = b ∧ (mk a b).2 = a) := by
  unfold mk; split <;> simp

theorem mk_edge {P : Graph p} {a b : Fin p} (h : P.Adj a b) : IsEdge P (mk a b) := by
  unfold mk; split
  · next l => exact ⟨l, h⟩
  · next l =>
    refine ⟨?_, P.symm h⟩
    rcases Nat.lt_trichotomy a.val b.val with x | x | x
    · exact (l x).elim
    · have : a = b := Fin.ext x
      subst this; exact (P.irrefl h).elim
    · exact x

theorem mk_self {e : Edge p} (h : e.1 < e.2) : mk e.1 e.2 = e := by unfold mk; rw [if_pos h]

/-- Every transfer of the positive theorem is a transfer by a simple graph. -/
theorem Transfer.simple {F : List (Tri n)} {ν τ : Nat} (h : Transfer F ν τ) : SimpleTransfer F ν τ := by
  classical
  obtain ⟨K, label, h7, ⟨⟨M, hM, lM⟩, uM⟩, ⟨⟨Q, hQ, lQ⟩, uQ⟩, hF, inj, meet, _⟩ := h
  have g : Good K := fun k hk => (h7 k hk).imp id fun h => ⟨by omega, h.2⟩
  let a : {e // IsE K e} → Fin (K.length * wd K) := fun e => ⟨code K (Root.fst e.1), code_lt (ends_in g e.2).1⟩
  let b : {e // IsE K e} → Fin (K.length * wd K) := fun e => ⟨code K (snd K e.1), code_lt (ends_in g e.2).2.1⟩
  have aa : ∀ {e f}, a e = a f → Root.fst e.1 = Root.fst f.1 := fun {e f} h =>
    code_inj (ends_in g e.2).1 (ends_in g f.2).1 (congrArg Fin.val h)
  have ab : ∀ {e f}, a e = b f → Root.fst e.1 = snd K f.1 := fun {e f} h =>
    code_inj (ends_in g e.2).1 (ends_in g f.2).2.1 (congrArg Fin.val h)
  have bb : ∀ {e f}, b e = b f → snd K e.1 = snd K f.1 := fun {e f} h =>
    code_inj (ends_in g e.2).2.1 (ends_in g f.2).2.1 (congrArg Fin.val h)
  let P : Graph (K.length * wd K) :=
    { Adj := fun x y => ∃ e, (x = a e ∧ y = b e) ∨ (x = b e ∧ y = a e)
      symm := fun ⟨e, h⟩ => ⟨e, h.elim (fun h => .inr ⟨h.2, h.1⟩) (fun h => .inl ⟨h.2, h.1⟩)⟩
      irrefl := fun ⟨e, h⟩ => (ends_in g e.2).2.2 (ab (h.elim (fun h => h.1.symm.trans h.2) (fun h => h.2.symm.trans h.1))) }
  let E : {e // IsE K e} → Edge (K.length * wd K) := fun e => mk (a e) (b e)
  have Ee : ∀ e, IsEdge P (E e) := fun e => mk_edge ⟨e, .inl ⟨rfl, rfl⟩⟩
  have Es : ∀ x, IsEdge P x → ∃ e, x = E e := by
    rintro x ⟨l, e, h⟩
    refine ⟨e, ?_⟩
    rw [← mk_self l]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, mk_comm]
  have Em : ∀ e f, EMeet (E e) (E f) ↔ Meet K e.1 f.1 := by
    intro e f
    have : EMeet (E e) (E f) ↔ (a e = a f ∨ a e = b f ∨ b e = a f ∨ b e = b f) := by
      unfold EMeet
      rcases mk_ends (a e) (b e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases mk_ends (a f) (b f) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp only [E, h1, h2, h3, h4]
      · constructor <;> (rintro (h | h | h | h) <;> simp [h])
      · constructor <;> (rintro (h | h | h | h) <;> simp [h])
      · constructor <;> (rintro (h | h | h | h) <;> simp [h])
    rw [this]
    constructor
    · rintro (h | h | h | h)
      · exact .inl (aa h)
      · exact .inr (.inl (ab h))
      · exact .inr (.inr (.inl (ab h.symm).symm))
      · exact .inr (.inr (.inr (bb h)))
    · rintro (h | h | h | h)
      · exact .inl (Fin.ext (congrArg (code K) h))
      · exact .inr (.inl (Fin.ext (congrArg (code K) h)))
      · exact .inr (.inr (.inl (Fin.ext (congrArg (code K) h))))
      · exact .inr (.inr (.inr (Fin.ext (congrArg (code K) h))))
  have self : ∀ e : Edge (K.length * wd K), EMeet e e := fun e => .inl rfl
  -- a matching of `P K` as a list of proper edges
  have att : ∃ M' : List {e // IsE K e}, M'.map (·.1) = M := by
    have : ∀ M : List (Nat × Nat), (∀ e ∈ M, IsE K e) → ∃ M' : List {e // IsE K e}, M'.map (·.1) = M := by
      intro M
      induction M with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons e M ih =>
        intro h
        obtain ⟨M', e'⟩ := ih fun f hf => h f (by simp [hf])
        exact ⟨⟨e, h e (by simp)⟩ :: M', by simp [e']⟩
    exact this M hM.2.1
  obtain ⟨M', eM⟩ := att
  have low : ∀ Q', PCover P Q' → τ ≤ Q'.length := by
    intro Q' h
    have := uQ (Q'.map fun v => (v.val / wd K, v.val % wd K)) (by
      intro e he
      have dec : ∀ v w, InR K w → v ∈ Q' → v.val = code K w →
          w ∈ Q'.map fun v => (v.val / wd K, v.val % wd K) := by
        intro v w hw hv e
        exact List.mem_map.2 ⟨v, hv, by rw [e]; exact code_div hw.2⟩
      have := h _ (Ee ⟨e, he⟩)
      have : a ⟨e, he⟩ ∈ Q' ∨ b ⟨e, he⟩ ∈ Q' := by
        rcases mk_ends (a ⟨e, he⟩) (b ⟨e, he⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [E, h1, h2] at this
        · exact this
        · exact this.symm
      exact this.imp (fun h => dec _ _ (ends_in g he).1 h rfl) (fun h => dec _ _ (ends_in g he).2.1 h rfl))
    simpa using this
  refine ⟨_, P, fun x => label (Classical.choose (Es x.1 x.2)), ⟨⟨M'.map E, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩, ⟨?_, low⟩, fun x => hF _, ?_, ?_⟩
  · have pw := hM.2.2; rw [← eM] at pw
    refine List.pairwise_map.2 ((List.pairwise_map.1 pw).imp ?_)
    intro e f nm h
    exact nm ((Em e f).1 (h ▸ self _))
  · intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx; exact Ee e
  · have pw := hM.2.2; rw [← eM] at pw
    refine List.pairwise_map.2 ((List.pairwise_map.1 pw).imp ?_)
    intro e f nm h; exact nm ((Em e f).1 h)
  · rw [List.length_map, ← lM, ← eM, List.length_map]
  · intro N hN
    have : ∀ N : List (Edge (K.length * wd K)), (∀ e ∈ N, IsEdge P e) →
        ∃ N' : List {e // IsE K e}, N'.map E = N := by
      intro N
      induction N with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons x N ih =>
        intro h
        obtain ⟨N', e'⟩ := ih fun f hf => h f (by simp [hf])
        obtain ⟨e, he⟩ := Es x (h x (by simp))
        exact ⟨e :: N', by simp [e', he]⟩
    obtain ⟨N', rfl⟩ := this N hN.2.1
    have := uM (N'.map (·.1)) ⟨?_, ?_, ?_⟩
    · simpa using this
    · refine List.pairwise_map.2 ((List.pairwise_map.1 hN.1).imp ?_)
      intro e f ne h; exact ne (congrArg E (Subtype.ext h))
    · intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx; exact e.2
    · refine List.pairwise_map.2 ((List.pairwise_map.1 hN.2.2).imp ?_)
      intro e f nm h; exact nm ((Em e f).2 h)
  · let Q' : List (Fin (K.length * wd K)) := Q.filterMap fun v => if h : code K v < K.length * wd K then some ⟨_, h⟩ else none
    have mem : ∀ v, v ∈ Q → (h : code K v < K.length * wd K) → (⟨_, h⟩ : Fin _) ∈ Q' := by
      intro v hv h; exact List.mem_filterMap.2 ⟨v, hv, by simp [h]⟩
    have cv : PCover P Q' := by
      intro x hx
      obtain ⟨e, rfl⟩ := Es x hx
      have : a e ∈ Q' ∨ b e ∈ Q' := (hQ e.1 e.2).imp (fun h => mem _ h _) (fun h => mem _ h _)
      rcases mk_ends (a e) (b e) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [E, h1, h2]
      · exact this
      · exact this.symm
    exact ⟨Q', cv, Nat.le_antisymm (lQ ▸ List.length_filterMap_le _ _) (low Q' cv)⟩
  · intro x y h
    have h := inj _ _ h
    have h1 := Classical.choose_spec (Es x.1 x.2)
    have h2 := Classical.choose_spec (Es y.1 y.2)
    exact Subtype.ext (h1.trans ((congrArg E h).trans h2.symm))
  · intro x y ne m
    have h1 := Classical.choose_spec (Es x.1 x.2)
    have h2 := Classical.choose_spec (Es y.1 y.2)
    refine meet _ _ (fun h => ne (Subtype.ext (h1.trans ((congrArg E h).trans h2.symm)))) ?_
    rw [h1, h2] at m; exact (Em _ _).1 m

/-! ### The chain system of a simple graph of maximum degree two -/

def en (e : Edge p) (s : Bool) : Fin p := match s with | false => e.1 | true => e.2

theorem emeet_iff {e f : Edge p} : EMeet e f ↔ ∃ s r, en e s = en f r := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨false, false, h⟩
    · exact ⟨false, true, h⟩
    · exact ⟨true, false, h⟩
    · exact ⟨true, true, h⟩
  · rintro ⟨s, r, h⟩
    cases s <;> cases r
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

open Classical in
noncomputable def psys (P : Graph p) : St (Edge p) where
  act := ((List.finRange p).flatMap fun a => (List.finRange p).map fun b => (a, b)).filter fun e => IsEdge P e
  len _ := 0
  at_ _ _ := none
  lk e s f r := IsEdge P e ∧ IsEdge P f ∧ e ≠ f ∧ en e s = en f r

theorem psys_act {P : Graph p} {e} : e ∈ (psys P).act ↔ IsEdge P e := by
  simp only [psys, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨⟨e.1, List.mem_finRange _, e.2, List.mem_finRange _, rfl⟩, h⟩⟩

/-- No vertex lies on three edges. -/
def MaxDeg2 (P : Graph p) : Prop := ∀ (v : Fin p) (e f g : Edge p), IsEdge P e → IsEdge P f → IsEdge P g →
  e ≠ f → e ≠ g → f ≠ g → (∃ s, en e s = v) → (∃ s, en f s = v) → (∃ s, en g s = v) → False

theorem finRange_nodup (p : Nat) : (List.finRange p).Nodup := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj l h => ?_
  simp only [List.getElem_finRange] at h
  have := congrArg Fin.val h
  simp at this; omega

theorem psys_ok {P : Graph p} (d : MaxDeg2 P) : OK (psys P) where
  nd := by
    refine List.Pairwise.sublist List.filter_sublist (nodup_flatMap.2 ⟨fun a _ => ?_, ?_⟩)
    · refine List.pairwise_map.2 ((finRange_nodup p).imp ?_)
      intro x y n h; exact n (congrArg Prod.snd h)
    · refine (finRange_nodup p).imp ?_
      intro x y n m h1 h2
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h1
      obtain ⟨_, _, h⟩ := List.mem_map.1 h2
      exact n (congrArg Prod.fst h).symm
  lk_act h := psys_act.2 h.1
  pos_le _ h := by cases h
  marked _ _ := .inl ⟨rfl, fun _ => rfl⟩
  symm h := ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  noself h := h.2.2.1 rfl
  one := by
    rintro e s f r f' r' ⟨h1, h2, h3, h4⟩ ⟨_, h2', h3', h4'⟩
    have : f = f' := Classical.byContradiction fun n =>
      d (en e s) e f f' h1 h2 h2' h3 h3' n ⟨s, rfl⟩ ⟨r, h4.symm⟩ ⟨r', h4'.symm⟩
    subst this
    refine ⟨rfl, ?_⟩
    have h := h4.symm.trans h4'
    have ne : f.1 ≠ f.2 := fun h => by have := h2.1; rw [h] at this; exact Nat.lt_irrefl _ this
    cases r <;> cases r'
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl
  deg2 _ _ h := by cases h
  deg3 _ _ _ _ h := by cases h
  host2 _ _ _ h := by cases h
  host3 _ _ _ _ _ _ h := by cases h

/-- A simple graph of maximum degree two contains at least `τ - ν` vertex-disjoint odd cycles. -/
theorem odd_cycles_of_gap {P : Graph p} (d : MaxDeg2 P) {ν τ : Nat} (hν : IsMax (PMatching P) ν)
    (hτ : IsMin (PCover P) τ) : ∃ Cs, Sol (psys P) Cs ∧ τ ≤ ν + Cs.length := by
  classical
  have ok := psys_ok d
  obtain ⟨Cs, S, l, _⟩ := transfer ok ν τ (fun I hI => hν.2 I ⟨hI.1, fun e he => psys_act.1 (hI.2.1 e he),
      (hI.1.and hI.2.2).imp_of_mem (by
        rintro e f he hf ⟨ne, nc⟩ m
        obtain ⟨s, r, h⟩ := emeet_iff.1 m
        exact nc (.inr ⟨s, r, psys_act.1 (hI.2.1 e he), psys_act.1 (hI.2.1 f hf), ne, h⟩))⟩) (by
    intro Q hQ
    obtain ⟨Q', l, _, h2⟩ := choose_list
      (l := Q.filter fun q => ∃ e, q.Cov (psys P) e)
      (P := fun q (v : Fin p) => ∀ e, q.Cov (psys P) e → e.1 = v ∨ e.2 = v) (by
        intro q hq
        obtain ⟨hq, e, c⟩ := by simpa only [List.mem_filter, decide_eq_true_eq] using hq
        cases q with
        | col k => obtain ⟨_, c⟩ := c; cases c
        | lk e s f r =>
          have v : (psys P).lk e s f r := hQ.1 _ hq
          refine ⟨en e s, fun x c => ?_⟩
          rcases c with rfl | rfl
          · cases s
            · exact .inl rfl
            · exact .inr rfl
          · rw [v.2.2.2]; cases r
            · exact .inl rfl
            · exact .inr rfl
        | one e => exact ⟨e.1, fun x c => by cases c; exact .inl rfl⟩)
    refine Nat.le_trans (hτ.2 Q' fun e he => ?_) (l ▸ List.length_filter_le _ _)
    obtain ⟨q, hq, c⟩ := hQ.2 e (psys_act.2 he)
    obtain ⟨v, hv, h⟩ := h2 q (by simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hq, e, c⟩)
    rcases h e c with h | h
    · exact .inl (by rw [h]; exact hv)
    · exact .inr (by rw [h]; exact hv))
  exact ⟨Cs, S, l⟩

end Tuza.Host
