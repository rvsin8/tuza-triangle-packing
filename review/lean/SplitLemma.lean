/-
Section 4 of Five.tex (group packing one, group cover at least three): groups as chains of
marks, the statement of the split lemma, and soundness of the refutation rules.
Core Lean only; no Mathlib, no axioms added.
-/
import GroupLemma
namespace Tuza
universe u

/-- The mark at a chosen end of a chain with marks `0, …, n`. -/
def endp (n : Nat) (s : Bool) : Nat := match s with | false => 0 | true => n

/-- Valid groups as chains. Group `g` has marks `0, …, len g`; consecutive marks are joined by a
positive even interval. `at_ g c = some i` says that colour `c` is carried by mark `i` of `g` (a
valid group has each colour at most once). `lk g s h r` is an odd interval joining end `s` of `g`
to end `r` of `h`. The number of groups is not bounded. -/
structure Chains (G : Type u) where
  len : G → Nat
  at_ : G → Fin 5 → Option Nat
  lk : G → Bool → G → Bool → Prop
  pos_le : ∀ {g c i}, at_ g c = some i → i ≤ len g
  /-- Every mark carries a colour. -/
  marked : ∀ g i, i ≤ len g → ∃ c, at_ g c = some i
  symm : ∀ {g s h r}, lk g s h r → lk h r g s
  /-- Valid groups have no link to themselves. -/
  noself : ∀ {g s r}, ¬ lk g s g r
  /-- A chain end is the end of at most one link. -/
  one : ∀ {g s h r h' r'}, lk g s h r → lk g s h' r' → h = h' ∧ r = r'
  /-- (colours at a mark) + (ordinary neighbours) ≤ 3, since a triangle has three edges.
  The mark `i` has an ordinary neighbour on its left iff `0 < i` or the left end is linked,
  and similarly on its right. -/
  deg2 : ∀ {g c d i}, c ≠ d → at_ g c = some i → at_ g d = some i →
    (0 < i ∨ ∃ h r, lk g false h r) → (i < len g ∨ ∃ h r, lk g true h r) → False
  deg3 : ∀ {g c d e i}, c ≠ d → d ≠ e → c ≠ e →
    at_ g c = some i → at_ g d = some i → at_ g e = some i →
    ((0 < i ∨ ∃ h r, lk g false h r) ∨ (i < len g ∨ ∃ h r, lk g true h r)) → False
  /-- Two host edges lie together on at most one triangle. -/
  host2 : ∀ {g h c d i j}, c ≠ d → at_ g c = some i → at_ g d = some i →
    at_ h c = some j → at_ h d = some j → g = h
  /-- Three host edges do not occur in pairs on three triangles from different groups. -/
  host3 : ∀ {g h k c d e i j l}, c ≠ d → d ≠ e → c ≠ e →
    at_ g c = some i → at_ g d = some i → at_ h d = some j → at_ h e = some j →
    at_ k c = some l → at_ k e = some l → g ≠ h → h ≠ k → g ≠ k → False

variable {G : Type u}

/-- Forget the order along chains: the group system of `GroupLemma.lean`. -/
def Chains.toSys (M : Chains G) : Sys G where
  has g c := (M.at_ g c).isSome
  link x y := ∃ s r, M.lk x s y r
  nonempty g := by obtain ⟨c, h⟩ := M.marked g 0 (Nat.zero_le _); exact ⟨c, by simp [h]⟩
  symm := by rintro a b ⟨s, r, h⟩; exact ⟨r, s, M.symm h⟩
  irrefl := by rintro a ⟨s, r, h⟩; exact M.noself h
  deg := by
    rintro a b c d ⟨s, _, h⟩ ⟨s', _, h'⟩ ⟨s'', _, h''⟩
    cases s <;> cases s' <;> cases s'' <;>
      first
      | exact .inl (M.one h h').1
      | exact .inr (.inr (M.one h' h'').1)
      | exact .inr (.inl (M.one h h'').1)

/-- A witness for a step between two groups: a common colour, or a link with its two ends. -/
inductive Wit where
  | col (c : Fin 5) | lk (s r : Bool)

/-- `w` joins mark `p` of `x` to mark `q` of `y`. -/
def StepAt (M : Chains G) (w : Wit) (x y : G) (p q : Nat) : Prop :=
  match w with
  | .col c => M.at_ x c = some p ∧ M.at_ y c = some q
  | .lk s r => M.lk x s y r ∧ p = endp (M.len x) s ∧ q = endp (M.len y) r

def SameCol (v w : Wit) : Prop := ∃ c, v = .col c ∧ w = .col c

/-- A witnessed triangle of groups together with its contact marks. Its lift runs along the
chain of each group from the incoming to the outgoing contact. -/
structure Lift (M : Chains G) where
  (a b c : G)
  (u v w : Wit)
  (pa qa pb qb pc qc : Nat)
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  su : StepAt M u a b qa pb
  sv : StepAt M v b c qb pc
  sw : StepAt M w c a qc pa
  uv : ¬ SameCol u v
  vw : ¬ SameCol v w
  wu : ¬ SameCol w u

/-- Mark `i` of group `g` lies on the lift. -/
def Lift.marks {M : Chains G} (T : Lift M) (g : G) (i : Nat) : Prop :=
  (g = T.a ∧ min T.pa T.qa ≤ i ∧ i ≤ max T.pa T.qa) ∨
  (g = T.b ∧ min T.pb T.qb ≤ i ∧ i ≤ max T.pb T.qb) ∨
  (g = T.c ∧ min T.pc T.qc ≤ i ∧ i ≤ max T.pc T.qc)

/-- The even interval between marks `i` and `i+1` of group `g` is traversed by the lift. -/
def Lift.gaps {M : Chains G} (T : Lift M) (g : G) (i : Nat) : Prop :=
  (g = T.a ∧ min T.pa T.qa ≤ i ∧ i < max T.pa T.qa) ∨
  (g = T.b ∧ min T.pb T.qb ≤ i ∧ i < max T.pb T.qb) ∨
  (g = T.c ∧ min T.pc T.qc ≤ i ∧ i < max T.pc T.qc)

/-- Two lifts with no common mark that leave some positive even interval unused. Each lift costs
one above the baseline and the unused interval saves at least one, so the total is at most one. -/
def Split (M : Chains G) : Prop :=
  ∃ T T' : Lift M, (∀ g i, ¬ (T.marks g i ∧ T'.marks g i)) ∧
    ∃ g i, i < M.len g ∧ ¬ T.gaps g i ∧ ¬ T'.gaps g i

/-! ### Two forced links at one group (Section 4.1) -/

theorem conflict_of_pack {M : Chains G} (hp : PackLE M.toSys 1) {x y : G} (n : x ≠ y) :
    (∃ c p q, M.at_ x c = some p ∧ M.at_ y c = some q) ∨ ∃ s r, M.lk x s y r := by
  apply Classical.byContradiction
  intro h
  have := hp [x, y] (by simp [n]) (by
    refine .cons ?_ (.cons (by simp) .nil)
    intro z hz; simp only [List.mem_singleton] at hz; subst hz
    rintro (⟨c, a, b⟩ | L)
    · obtain ⟨p, a⟩ := Option.isSome_iff_exists.1 a
      obtain ⟨q, b⟩ := Option.isSome_iff_exists.1 b
      exact h (.inl ⟨c, p, q, a, b⟩)
    · exact h (.inr L))
  simp at this

/-- One lift at `g`: enter by the link to `U` at end `s`, leave by colour `X` to `J`. -/
theorem side_lift {M : Chains G} (hp : PackLE M.toSys 1) {g U J : G} {s r : Bool} {X : Fin 5}
    {p j : Nat} (L : M.lk g s U r) (hX : M.at_ g X = some p) (hJ : M.at_ J X = some j)
    (dU : ∀ c i k, M.at_ g c = some i → M.at_ U c = some k → False)
    (gU : g ≠ U) (gJ : g ≠ J) (UJ : U ≠ J) :
    ∃ T : Lift M, T.a = g ∧ T.b = U ∧ T.c = J ∧ T.pa = p ∧ T.qa = endp (M.len g) s := by
  rcases conflict_of_pack hp UJ with ⟨c, k, l, h1, h2⟩ | ⟨s', r', h⟩
  · exact ⟨⟨g, U, J, .lk s r, .col c, .col X, p, _, _, k, l, j, gU, UJ, gJ, ⟨L, rfl, rfl⟩, ⟨h1, h2⟩,
      ⟨hJ, hX⟩, (by rintro ⟨_, e, _⟩; cases e),
      (by rintro ⟨d, e, e'⟩; cases e; cases e'; exact dU _ _ _ hX h1),
      (by rintro ⟨_, _, e⟩; cases e)⟩, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨g, U, J, .lk s r, .lk s' r', .col X, p, _, _, _, _, j, gU, UJ, gJ, ⟨L, rfl, rfl⟩,
      ⟨h, rfl, rfl⟩, ⟨hJ, hX⟩, (by rintro ⟨_, e, _⟩; cases e), (by rintro ⟨_, e, _⟩; cases e),
      (by rintro ⟨_, _, e⟩; cases e)⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem split_lt {M : Chains G} (hp : PackLE M.toSys 1) {g U V J K : G} {r r' : Bool} {X Y : Fin 5}
    {p q j k : Nat} (L : M.lk g false U r) (L' : M.lk g true V r')
    (hX : M.at_ g X = some p) (hY : M.at_ g Y = some q) (lt : p < q)
    (hJ : M.at_ J X = some j) (hK : M.at_ K Y = some k)
    (dU : ∀ c i k, M.at_ g c = some i → M.at_ U c = some k → False)
    (dV : ∀ c i k, M.at_ g c = some i → M.at_ V c = some k → False)
    (gU : g ≠ U) (gV : g ≠ V) (gJ : g ≠ J) (gK : g ≠ K) (UV : U ≠ V) (UJ : U ≠ J) (UK : U ≠ K)
    (VJ : V ≠ J) (VK : V ≠ K) (JK : J ≠ K) : Split M := by
  obtain ⟨T, a, b, c, d, e⟩ := side_lift hp L hX hJ dU gU gJ UJ
  obtain ⟨T', a', b', c', d', e'⟩ := side_lift hp L' hY hK dV gV gK VK
  have hq := M.pos_le hY
  refine ⟨T, T', ?_, g, p, by omega, ?_, ?_⟩
  · rintro h i ⟨m, m'⟩
    simp only [Lift.marks, a, b, c, d, e, a', b', c', d', e', endp] at m m'
    rcases m with ⟨rfl, m⟩ | ⟨rfl, m⟩ | ⟨rfl, m⟩ <;> rcases m' with ⟨h, m'⟩ | ⟨h, m'⟩ | ⟨h, m'⟩ <;>
      first
      | omega
      | exact absurd h ‹_›
      | exact absurd h.symm ‹_›
  · simp only [Lift.gaps, a, b, c, d, e, endp]
    rintro (⟨_, m⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · omega
    · exact gU h
    · exact gJ h
  · simp only [Lift.gaps, a', b', c', d', e', endp]
    rintro (⟨_, m⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · omega
    · exact gV h
    · exact gK h

/-- Section 4.1. If `g` is linked to two groups `U, V` sharing no colour with it, and two further
groups carry different colours of `g`, then two suitable lifts exist. -/
theorem split_forced {M : Chains G} (hp : PackLE M.toSys 1) {g U V J K : G} {X Y : Fin 5}
    {p q j k : Nat} (L : ∃ s r, M.lk g s U r) (L' : ∃ s r, M.lk g s V r)
    (hX : M.at_ g X = some p) (hY : M.at_ g Y = some q) (XY : X ≠ Y)
    (hJ : M.at_ J X = some j) (hK : M.at_ K Y = some k)
    (dU : ∀ c i k, M.at_ g c = some i → M.at_ U c = some k → False)
    (dV : ∀ c i k, M.at_ g c = some i → M.at_ V c = some k → False)
    (gU : g ≠ U) (gV : g ≠ V) (gJ : g ≠ J) (gK : g ≠ K) (UV : U ≠ V) (UJ : U ≠ J) (UK : U ≠ K)
    (VJ : V ≠ J) (VK : V ≠ K) (JK : J ≠ K) : Split M := by
  obtain ⟨s, r, L⟩ := L
  obtain ⟨s', r', L'⟩ := L'
  have hq := M.pos_le hY
  have hP := M.pos_le hX
  have pq : (∃ h r, M.lk g false h r) → (∃ h r, M.lk g true h r) → p ≠ q := by
    rintro a b rfl; exact M.deg2 XY hX hY (.inr a) (.inr b)
  cases s <;> cases s'
  · exact absurd (M.one L L').1 UV
  · rcases Nat.lt_or_gt_of_ne (pq ⟨_, _, L⟩ ⟨_, _, L'⟩) with lt | lt
    · exact split_lt hp L L' hX hY lt hJ hK dU dV gU gV gJ gK UV UJ UK VJ VK JK
    · exact split_lt hp L L' hY hX lt hK hJ dU dV gU gV gK gJ UV UK UJ VK VJ JK.symm
  · rcases Nat.lt_or_gt_of_ne (pq ⟨_, _, L'⟩ ⟨_, _, L⟩) with lt | lt
    · exact split_lt hp L' L hX hY lt hJ hK dV dU gV gU gJ gK UV.symm VJ VK UJ UK JK
    · exact split_lt hp L' L hY hX lt hK hJ dV dU gV gU gK gJ UV.symm VK VJ UK UJ JK.symm
  · exact absurd (M.one L L').1 UV

/-! ### Refutations of partial records -/

/-- The record `(S,E)` embeds in no counterexample to the split lemma. -/
def RefS (S : List Nat) (E : List (Nat × Nat)) : Prop :=
  ∀ (G : Type u) (M : Chains G), PackLE M.toSys 1 → CoverGE M.toSys 3 → ¬ Split M →
    ∀ f : Nat → G, Emb M.toSys S E f → False

/-- Groups `i, j` of the record are distinct with disjoint supports. -/
noncomputable def disjB (S : List Nat) (i j : Nat) : Bool :=
  Nat.blt i (len S) && (Nat.blt j (len S) && (ne i j && Nat.beq (Nat.land (get S i) (get S j)) 0))

theorem disjB_spec {S i j} (h : disjB S i j = true) :
    i < S.length ∧ j < S.length ∧ i ≠ j ∧ Nat.land (get S i) (get S j) = 0 := by
  simp only [disjB, len_eq, Bool.and_eq_true, Nat.blt, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨h.1, h.2.1, ne_spec h.2.2.1, h.2.2.2⟩

theorem disj_link {M : Chains G} {S E f i j} (hp : PackLE M.toSys 1) (emb : Emb M.toSys S E f)
    (h : disjB S i j = true) : M.toSys.link (f i) (f j) := by
  obtain ⟨hi, hj, n, z⟩ := disjB_spec h
  rcases conflict_of_pack hp (fun e => n (emb.inj _ _ hi hj e)) with ⟨c, p, q, a, b⟩ | L
  · exact (land_zero z ((emb.supp _ hi c).symm.trans (by simp [Chains.toSys, a]))
      ((emb.supp _ hj c).symm.trans (by simp [Chains.toSys, b]))).elim
  · exact L

theorem sruleI {S E} (i j : Nat) (h : disjB S i j = true)
    (k : RefS.{u} S ((i, j) :: E)) : RefS.{u} S E := by
  intro G M hp hq ns f emb
  refine k G M hp hq ns f ⟨emb.supp, emb.inj, ?_⟩
  intro a b m
  cases m with
  | head => exact disj_link hp emb h
  | tail _ m => exact emb.edge _ _ m

theorem sruleD {S E} (i j : Nat) (h : (disjB S i j && sat (len S) E i j) = true) :
    RefS.{u} S E := by
  intro G M hp hq ns f emb
  simp only [len_eq, Bool.and_eq_true] at h
  exact sat_spec emb (disjB_spec h.1).2.1 h.2 (disj_link hp emb h.1)

/-- A cheap cover of the record forces a new group avoiding the colours paid for. This is the
argument of `ruleC`, stated for one system. -/
theorem cover_step {M : Sys G} {q S E f} (emb : Emb M S E f) (hq : CoverGE M q)
    (cs : List (Fin 5)) (ps : List (Nat × Nat)) (sg kids : List Nat)
    (h : checkC q S E cs ps sg kids = true)
    (hE : E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S)) = true) :
    ∃ m ∈ kids, ∃ f', Emb M (S ++ [m]) E f' := by
  rw [len_eq] at hE
  simp only [checkC, len_eq, anyC_eq, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, hps⟩, hcov⟩, hk⟩ := h
  have hc : cs.length + ps.length + sg.length < q := by simpa [Nat.blt] using hc
  have hcov := allB_spec hcov
  have hk := allB_spec hk
  let rs : List (Res G) := cs.map .col ++ ps.map (fun e => .link (f e.1) (f e.2)) ++
    sg.map (fun i => .one (f i))
  have val : ∀ r ∈ rs, r.Valid M := by
    intro r hr
    simp only [rs, List.mem_append, List.mem_map] at hr
    rcases hr with (⟨c, _, rfl⟩ | ⟨e, he, rfl⟩) | ⟨i, _, rfl⟩
    · trivial
    · exact emb.mem (List.all_eq_true.1 hps e he)
    · trivial
  have cov : ∀ i, i < S.length → ∃ r ∈ rs, r.Covers M (f i) := by
    intro i hi
    have := hcov i hi
    simp only [Bool.or_eq_true, List.any_eq_true] at this
    rcases this with (⟨c, hc, t⟩ | ⟨e, he, t⟩) | t
    · exact ⟨.col c, by simp [rs, hc], by simpa [Res.Covers, emb.supp i hi c] using t⟩
    · refine ⟨.link (f e.1) (f e.2), ?_, ?_⟩
      · simp only [rs, List.mem_append, List.mem_map]
        exact .inl (.inr ⟨e, he, rfl⟩)
      · simp only [Nat.beq_eq] at t
        rcases t with t | t
        · exact .inl (by rw [t])
        · exact .inr (by rw [t])
    · refine ⟨.one (f i), ?_, rfl⟩
      simp only [rs, List.mem_append, List.mem_map]
      exact .inr ⟨i, memN_spec t, rfl⟩
  by_cases all : ∀ g, ∃ r ∈ rs, r.Covers M g
  · have := hq rs val all
    simp [rs] at this
    omega
  · obtain ⟨g, hgc⟩ := Classical.not_forall.1 all
    obtain ⟨m, hm, sm⟩ := exists_mask (M.has g)
    have notcs : ∀ c ∈ cs, m.testBit c.val = false := by
      intro c hc
      rw [← sm c]
      cases e : M.has g c with
      | false => rfl
      | true => exact absurd ⟨.col c, by simp [rs, hc], e⟩ hgc
    have m0 : m ≠ 0 := by
      rintro rfl
      obtain ⟨c, hc⟩ := M.nonempty g
      rw [sm c] at hc; simp at hc
    have mk : m ∈ kids := by
      have := hk m hm
      simp only [Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at this
      rcases this with (h | ⟨c, hc, t⟩) | h
      · exact absurd h m0
      · rw [notcs c hc] at t; cases t
      · exact memN_spec h
    have new : ∀ i, i < S.length → f i ≠ g := by
      rintro i hi rfl; exact hgc (cov i hi)
    let f' : Nat → G := fun i => if i = S.length then g else f i
    have fl : f' S.length = g := by simp [f']
    have fo : ∀ i, i < S.length → f' i = f i := by
      intro i hi; have : i ≠ S.length := by omega
      simp [f', this]
    refine ⟨m, mk, f', ?_, ?_, ?_⟩
    · intro i hi c
      simp only [List.length_append, List.length_singleton] at hi
      by_cases e : i = S.length
      · subst e; rw [fl, sm c, get_append_len]
      · have hi : i < S.length := by omega
        rw [fo i hi, emb.supp i hi c, get_append_left hi]
    · intro i j hi hj e
      simp only [List.length_append, List.length_singleton] at hi hj
      by_cases ei : i = S.length <;> by_cases ej : j = S.length
      · omega
      · have hj : j < S.length := by omega
        rw [ei, fl, fo j hj] at e; exact absurd e.symm (new j hj)
      · have hi : i < S.length := by omega
        rw [ej, fl, fo i hi] at e; exact absurd e (new i hi)
      · rw [fo i (by omega), fo j (by omega)] at e
        exact emb.inj _ _ (by omega) (by omega) e
    · intro a b hab
      have := List.all_eq_true.1 hE _ hab
      simp only [Bool.and_eq_true, Nat.blt, Nat.ble_eq] at this
      rw [fo a this.1, fo b this.2]; exact emb.edge _ _ hab

theorem sruleC {S E} (cs : List (Fin 5)) (ps : List (Nat × Nat)) (sg kids : List Nat)
    (h : checkC 3 S E cs ps sg kids = true)
    (k : AllP (fun m => RefS.{u} (S ++ [m]) E) kids)
    (hE : E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S)) = true) :
    RefS.{u} S E := by
  intro G M hp hq ns f emb
  obtain ⟨m, hm, f', emb'⟩ := cover_step emb hq cs ps sg kids h hE
  exact AllP_spec k m hm G M hp hq ns f' emb'

/-! ### Leaf rule: two forced links -/

noncomputable def checkF (S : List Nat) (E : List (Nat × Nat)) (g U V J K : Nat) (X Y : Fin 5) : Bool :=
  disjB S g U && (disjB S g V && (memE g U E && (memE g V E && (Nat.blt J (len S) && (Nat.blt K (len S) &&
  (ne g J && (ne g K && (ne U V && (ne U J && (ne U K && (ne V J && (ne V K && (ne J K &&
  (ne X.val Y.val && (tb (get S g) X.val && (tb (get S g) Y.val && (tb (get S J) X.val &&
  tb (get S K) Y.val)))))))))))))))))

theorem Emb.at_ {M : Chains G} {S E f i} {c : Fin 5} (emb : Emb M.toSys S E f) (hi : i < S.length)
    (t : tb (get S i) c.val = true) : ∃ p, M.at_ (f i) c = some p :=
  Option.isSome_iff_exists.1 ((emb.supp i hi c).trans ((tb_eq _ _).symm.trans t))

theorem Emb.disj {M : Chains G} {S E f i j} (emb : Emb M.toSys S E f) (h : disjB S i j = true) :
    ∀ c p q, M.at_ (f i) c = some p → M.at_ (f j) c = some q → False := by
  obtain ⟨hi, hj, _, z⟩ := disjB_spec h
  intro c p q a b
  exact land_zero z ((emb.supp _ hi c).symm.trans (by simp [Chains.toSys, a]))
    ((emb.supp _ hj c).symm.trans (by simp [Chains.toSys, b]))

theorem sruleF {S E} (g U V J K : Nat) (X Y : Fin 5) (h : checkF S E g U V J K X Y = true) :
    RefS.{u} S E := by
  intro G M hp hq ns f emb
  simp only [checkF, len_eq, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h
  obtain ⟨dU, dV, eU, eV, hJ, hK, gJ, gK, UV, UJ, UK, VJ, VK, JK, XY, tX, tY, tJ, tK⟩ := h
  obtain ⟨hg, hU, gU, _⟩ := disjB_spec dU
  obtain ⟨_, hV, gV, _⟩ := disjB_spec dV
  obtain ⟨p, aX⟩ := emb.at_ hg tX
  obtain ⟨q, aY⟩ := emb.at_ hg tY
  obtain ⟨j, aJ⟩ := emb.at_ hJ tJ
  obtain ⟨k, aK⟩ := emb.at_ hK tK
  have n : ∀ {a b}, a < S.length → b < S.length → a ≠ b → f a ≠ f b :=
    fun ha hb n e => n (emb.inj _ _ ha hb e)
  exact ns (split_forced hp (emb.mem eU) (emb.mem eV) aX aY (fun e => ne_spec XY (congrArg _ e)) aJ aK
    (emb.disj dU) (emb.disj dV) (n hg hU gU) (n hg hV gV) (n hg hJ (ne_spec gJ)) (n hg hK (ne_spec gK))
    (n hU hV (ne_spec UV)) (n hU hJ (ne_spec UJ)) (n hU hK (ne_spec UK)) (n hV hJ (ne_spec VJ))
    (n hV hK (ne_spec VK)) (n hJ hK (ne_spec JK)))

/-! ### Leaf rule: group-disjoint lifts force chains to be single marks

A contact of group `i` is coded by a colour `c < 5`, or by `5 + j` for the link to group `j`. -/

theorem memE_symm {i j E} (h : memE i j E = true) : memE j i E = true := by
  induction E with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨x, y⟩ := e
    simp only [memE_cons, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | h
    · exact .inr (.inl ⟨b, a⟩)
    · exact .inl ⟨b, a⟩
    · exact .inr (.inr (ih h))

/-- Contact positions realising a record. -/
structure Con (M : Chains G) (S : List Nat) (E : List (Nat × Nat)) (f : Nat → G)
    (sd : Nat → Nat → Bool) (con : Nat → Nat → Nat) : Prop where
  col : ∀ i (c : Fin 5), i < S.length → tb (get S i) c.val = true → M.at_ (f i) c = some (con i c.val)
  side : ∀ i j, memE i j E = true → M.lk (f i) (sd i j) (f j) (sd j i)
  link : ∀ i j, con i (5 + j) = endp (M.len (f i)) (sd i j)

theorem exists_con {M : Chains G} {S E f} (emb : Emb M.toSys S E f) : ∃ sd con, Con M S E f sd con := by
  have ch : ∀ e : Nat × Nat, ∃ p : Bool × Bool, memE e.1 e.2 E = true → M.lk (f e.1) p.1 (f e.2) p.2 := by
    intro e
    by_cases h : memE e.1 e.2 E = true
    · obtain ⟨s, r, L⟩ := emb.mem h; exact ⟨(s, r), fun _ => L⟩
    · exact ⟨(true, true), fun h' => absurd h' h⟩
  obtain ⟨P, hP⟩ := Classical.axiomOfChoice ch
  let sd : Nat → Nat → Bool := fun i j => if i < j then (P (i, j)).1 else (P (j, i)).2
  refine ⟨sd, fun i k => if h : k < 5 then (M.at_ (f i) ⟨k, h⟩).getD 0 else
    endp (M.len (f i)) (sd i (k - 5)), ?_, ?_, ?_⟩
  · intro i c hi t
    obtain ⟨p, a⟩ := emb.at_ hi t
    simp [a]
  · intro i j h
    have h' := memE_symm h
    rcases Nat.lt_trichotomy i j with l | l | l
    · have : ¬ j < i := by omega
      simpa [sd, l, this] using hP (i, j) h
    · subst l; obtain ⟨_, _, L⟩ := emb.mem h; exact (M.noself L).elim
    · have : ¬ i < j := by omega
      simpa [sd, l, this] using M.symm (hP (j, i) h')
  · intro i j
    have : ¬ 5 + j < 5 := by omega
    simp [this]

/-- Every interval of group `i` lies between contacts `x` and `y`. -/
def Full (M : Chains G) (f : Nat → G) (con : Nat → Nat → Nat) (i x y : Nat) : Prop :=
  ∀ t, t < M.len (f i) → min (con i x) (con i y) ≤ t ∧ t < max (con i x) (con i y)

/-- The contact code for witness `w` towards group `o` (`w = 5` means the link). -/
def cod (w o : Nat) : Nat := cond (Nat.blt w 5) w (Nat.add 5 o)

noncomputable def stepB (S : List Nat) (E : List (Nat × Nat)) (w x y : Nat) : Bool :=
  cond (Nat.blt w 5) (tb (get S x) w && tb (get S y) w) (memE x y E)
def difB (u v : Nat) : Bool := Nat.ble 5 u || ne u v

/-- The triangle `[a,b,c,u,v,w]`: groups `a,b,c`, witnesses `u` for `ab`, `v` for `bc`, `w` for `ca`. -/
noncomputable def triB (S : List Nat) (E : List (Nat × Nat)) (a b c u v w : Nat) : Bool :=
  Nat.blt a (len S) && (Nat.blt b (len S) && (Nat.blt c (len S) && (ne a b && (ne b c && (ne a c &&
  (stepB S E u a b && (stepB S E v b c && (stepB S E w c a && (difB u v && (difB v w && difB w u))))))))))

def wit (sd : Nat → Nat → Bool) (w x y : Nat) : Wit :=
  if h : w < 5 then .col ⟨w, h⟩ else .lk (sd x y) (sd y x)

theorem step_spec {M : Chains G} {S E f sd con} (C : Con M S E f sd con) {w x y}
    (hx : x < S.length) (hy : y < S.length) (h : stepB S E w x y = true) :
    StepAt M (wit sd w x y) (f x) (f y) (con x (cod w y)) (con y (cod w x)) := by
  by_cases l : w < 5
  · have e : Nat.blt w 5 = true := by simp only [Nat.blt, Nat.ble_eq]; omega
    simp only [stepB, e, cond_true, Bool.and_eq_true] at h
    simp only [wit, l, dif_pos, cod, e, cond_true, StepAt]
    exact ⟨C.col x ⟨w, l⟩ hx h.1, C.col y ⟨w, l⟩ hy h.2⟩
  · have e : Nat.blt w 5 = false := by
      simp only [Nat.blt, Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
    simp only [stepB, e, cond_false] at h
    simp only [wit, l, dif_neg, not_false_eq_true, cod, e, cond_false, StepAt]
    exact ⟨C.side _ _ h, C.link _ _, C.link _ _⟩

theorem dif_spec {sd u v x y x' y'} (h : difB u v = true) : ¬ SameCol (wit sd u x y) (wit sd v x' y') := by
  rintro ⟨c, a, b⟩
  by_cases l : u < 5 <;> by_cases l' : v < 5 <;> simp [wit, l, l'] at a b
  simp only [difB, Bool.or_eq_true, Nat.ble_eq] at h
  rcases h with h | h
  · omega
  · exact ne_spec h (by have := congrArg Fin.val a; have := congrArg Fin.val b; simp_all)

/-- The lift of a checked triangle. -/
theorem tri_spec {M : Chains G} {S E f sd con} (emb : Emb M.toSys S E f) (C : Con M S E f sd con)
    {a b c u v w} (h : triB S E a b c u v w = true) :
    ∃ T : Lift M, T.a = f a ∧ T.b = f b ∧ T.c = f c ∧
      T.pa = con a (cod w c) ∧ T.qa = con a (cod u b) ∧ T.pb = con b (cod u a) ∧
      T.qb = con b (cod v c) ∧ T.pc = con c (cod v b) ∧ T.qc = con c (cod w a) := by
  simp only [triB, len_eq, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h
  obtain ⟨ha, hb, hc, ab, bc, ac, su, sv, sw, uv, vw, wu⟩ := h
  have n : ∀ {a b}, a < S.length → b < S.length → ne a b = true → f a ≠ f b :=
    fun ha hb n e => ne_spec n (emb.inj _ _ ha hb e)
  exact ⟨⟨f a, f b, f c, wit sd u a b, wit sd v b c, wit sd w c a, _, _, _, _, _, _,
    n ha hb ab, n hb hc bc, n ha hc ac, step_spec C ha hb su, step_spec C hb hc sv,
    step_spec C hc ha sw, dif_spec uv, dif_spec vw, dif_spec wu⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def eq2 (x y p q : Nat) : Bool := (Nat.beq x p && Nat.beq y q) || (Nat.beq x q && Nat.beq y p)
theorem eq2_spec {x y p q} (h : eq2 x y p q = true) : (x = p ∧ y = q) ∨ (x = q ∧ y = p) := by
  simpa only [eq2, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] using h

/-- The triangle visits group `i` with contacts `x, y`. -/
def hitB (a b c u v w i x y : Nat) : Bool :=
  (Nat.beq i a && eq2 x y (cod w c) (cod u b)) || ((Nat.beq i b && eq2 x y (cod u a) (cod v c)) ||
  (Nat.beq i c && eq2 x y (cod v b) (cod w a)))
def offB (a b c i : Nat) : Bool := ne i a && (ne i b && ne i c)

/-- A pair of triangles is a list of twelve numbers. -/
noncomputable def pairB (S : List Nat) (E : List (Nat × Nat)) (p : List Nat) : Bool :=
  triB S E (get p 0) (get p 1) (get p 2) (get p 3) (get p 4) (get p 5) &&
  (triB S E (get p 6) (get p 7) (get p 8) (get p 9) (get p 10) (get p 11) &&
  (offB (get p 6) (get p 7) (get p 8) (get p 0) && (offB (get p 6) (get p 7) (get p 8) (get p 1) &&
   offB (get p 6) (get p 7) (get p 8) (get p 2))))

noncomputable def pairFull (p : List Nat) (i x y : Nat) : Bool :=
  hitB (get p 0) (get p 1) (get p 2) (get p 3) (get p 4) (get p 5) i x y ||
  (hitB (get p 6) (get p 7) (get p 8) (get p 9) (get p 10) (get p 11) i x y ||
  (offB (get p 0) (get p 1) (get p 2) i && offB (get p 6) (get p 7) (get p 8) i))

theorem off_spec {a b c i} (h : offB a b c i = true) : i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  simp only [offB, Bool.and_eq_true] at h
  exact ⟨ne_spec h.1, ne_spec h.2.1, ne_spec h.2.2⟩

set_option maxHeartbeats 1000000 in
theorem pair_spec {M : Chains G} {S E f sd con} (ns : ¬ Split M) (emb : Emb M.toSys S E f)
    (C : Con M S E f sd con) {p} (h : pairB S E p = true) {i x y} (hi : i < S.length)
    (hf : pairFull p i x y = true) : Full M f con i x y := by
  simp only [pairB, Bool.and_eq_true] at h
  obtain ⟨t1, t2, o1, o2, o3⟩ := h
  have o1 := off_spec o1; have o2 := off_spec o2; have o3 := off_spec o3
  have b1 := t1; have b2 := t2
  simp only [triB, len_eq, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at b1 b2
  obtain ⟨ha, hb, hc, ab, bc, ac, _⟩ := b1
  obtain ⟨ha', hb', hc', ab', bc', ac', _⟩ := b2
  have ab := ne_spec ab; have bc := ne_spec bc; have ac := ne_spec ac
  have ab' := ne_spec ab'; have bc' := ne_spec bc'; have ac' := ne_spec ac'
  obtain ⟨T, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := tri_spec emb C t1
  obtain ⟨T', d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := tri_spec emb C t2
  simp only [pairFull, hitB, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hf
  generalize get p 0 = a at *; generalize get p 1 = b at *; generalize get p 2 = c at *
  generalize get p 6 = a' at *; generalize get p 7 = b' at *; generalize get p 8 = c' at *
  have inj : ∀ {x y}, x < S.length → y < S.length → f x = f y → x = y := fun h h' => emb.inj _ _ h h'
  have dis : ∀ g i, ¬ (T.marks g i ∧ T'.marks g i) := by
    rintro g i ⟨m, m'⟩
    simp only [Lift.marks, e1, e2, e3, d1, d2, d3] at m m'
    rcases m with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases m' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact o1.1 (inj ha ha' h)
    · exact o1.2.1 (inj ha hb' h)
    · exact o1.2.2 (inj ha hc' h)
    · exact o2.1 (inj hb ha' h)
    · exact o2.2.1 (inj hb hb' h)
    · exact o2.2.2 (inj hb hc' h)
    · exact o3.1 (inj hc ha' h)
    · exact o3.2.1 (inj hc hb' h)
    · exact o3.2.2 (inj hc hc' h)
  intro t ht
  have key : T.gaps (f i) t ∨ T'.gaps (f i) t := by
    apply Classical.byContradiction
    intro no
    exact ns ⟨T, T', dis, f i, t, ht, fun h => no (.inl h), fun h => no (.inr h)⟩
  have K : (i = a ∧ min (con a (cod (get p 5) c)) (con a (cod (get p 3) b)) ≤ t ∧
        t < max (con a (cod (get p 5) c)) (con a (cod (get p 3) b))) ∨
      (i = b ∧ min (con b (cod (get p 3) a)) (con b (cod (get p 4) c)) ≤ t ∧
        t < max (con b (cod (get p 3) a)) (con b (cod (get p 4) c))) ∨
      (i = c ∧ min (con c (cod (get p 4) b)) (con c (cod (get p 5) a)) ≤ t ∧
        t < max (con c (cod (get p 4) b)) (con c (cod (get p 5) a))) ∨
      (i = a' ∧ min (con a' (cod (get p 11) c')) (con a' (cod (get p 9) b')) ≤ t ∧
        t < max (con a' (cod (get p 11) c')) (con a' (cod (get p 9) b'))) ∨
      (i = b' ∧ min (con b' (cod (get p 9) a')) (con b' (cod (get p 10) c')) ≤ t ∧
        t < max (con b' (cod (get p 9) a')) (con b' (cod (get p 10) c'))) ∨
      (i = c' ∧ min (con c' (cod (get p 10) b')) (con c' (cod (get p 11) a')) ≤ t ∧
        t < max (con c' (cod (get p 10) b')) (con c' (cod (get p 11) a'))) := by
    simp only [Lift.gaps, e1, e2, e3, e4, e5, e6, e7, e8, e9, d1, d2, d3, d4, d5, d6, d7, d8, d9] at key
    rcases key with (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩) | (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
    · exact .inl ⟨inj hi ha h, k⟩
    · exact .inr (.inl ⟨inj hi hb h, k⟩)
    · exact .inr (.inr (.inl ⟨inj hi hc h, k⟩))
    · exact .inr (.inr (.inr (.inl ⟨inj hi ha' h, k⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨inj hi hb' h, k⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨inj hi hc' h, k⟩))))
  -- the visit recorded by `hitB` is the only possible one
  have fin : ∀ {j x' y'}, eq2 x y x' y' = true → i = j →
      min (con j x') (con j y') ≤ t ∧ t < max (con j x') (con j y') →
      min (con i x) (con i y) ≤ t ∧ t < max (con i x) (con i y) := by
    rintro j x' y' q rfl k
    rcases eq2_spec q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact k
    · omega
  rcases hf with (⟨r, q⟩ | ⟨r, q⟩ | ⟨r, q⟩) | (⟨r, q⟩ | ⟨r, q⟩ | ⟨r, q⟩) | ⟨q, q'⟩
  all_goals first
    | (have q := off_spec q; have q' := off_spec q'
       rcases K with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
       · exact absurd h q.1
       · exact absurd h q.2.1
       · exact absurd h q.2.2
       · exact absurd h q'.1
       · exact absurd h q'.2.1
       · exact absurd h q'.2.2)
    | (rcases K with ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩ <;>
        first
        | exact fin q h k
        | (exfalso; clear k q fin; omega))

/-- `x` and `y` span group `i`: shown by a pair of lifts, or because they are its two links. -/
noncomputable def fullB (P : List (List Nat)) (E : List (Nat × Nat)) (i x y : Nat) : Bool :=
  P.any (fun p => pairFull p i x y) ||
  (Nat.ble 5 x && (Nat.ble 5 y && (ne x y && (memE i (Nat.sub x 5) E && memE i (Nat.sub y 5) E))))

/-- Reasons for group `i` to be a single mark. `[0,c]`: its only colour is `c`. `[1,x,y,z]`: three
contacts pairwise span it. `[2,l]`: the link to `l` and each of its colours span it. -/
noncomputable def sgl (S : List Nat) (E : List (Nat × Nat)) (P : List (List Nat)) (i : Nat)
    (r : List Nat) : Bool :=
  Nat.blt i (len S) &&
  cond (Nat.beq (get r 0) 0) (allB 5 (fun c => Nat.beq c (get r 1) || !(tb (get S i) c)))
  (cond (Nat.beq (get r 0) 1)
    (fullB P E i (get r 1) (get r 2) && (fullB P E i (get r 2) (get r 3) && fullB P E i (get r 1) (get r 3)))
    (memE i (get r 1) E && allB 5 (fun c => !(tb (get S i) c) || fullB P E i c (Nat.add 5 (get r 1)))))

theorem sides_ne {M : Chains G} {S E f sd con} (emb : Emb M.toSys S E f) (C : Con M S E f sd con)
    (hE : E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S)) = true) {i j k}
    (h : memE i j E = true) (h' : memE i k E = true) (n : j ≠ k) : sd i j ≠ sd i k := by
  have bd : ∀ {j}, memE i j E = true → j < S.length := by
    intro j m
    rcases memE_spec m with m | m <;> have := List.all_eq_true.1 hE _ m <;>
      simp only [len_eq, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at this <;> omega
  intro e
  have L := C.side _ _ h
  rw [e] at L
  exact n (emb.inj _ _ (bd h) (bd h') (M.one L (C.side _ _ h')).1)

theorem full_spec {M : Chains G} {S E f sd con P} (ns : ¬ Split M) (emb : Emb M.toSys S E f)
    (C : Con M S E f sd con) (hP : P.all (pairB S E) = true)
    (hE : E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S)) = true) {i x y}
    (hi : i < S.length) (h : fullB P E i x y = true) : Full M f con i x y := by
  simp only [fullB, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  rcases h with ⟨p, m, h⟩ | ⟨hx, hy, n, e, e'⟩
  · exact pair_spec ns emb C (List.all_eq_true.1 hP p m) hi h
  · have hx' : x = 5 + (x - 5) := by omega
    have hy' : y = 5 + (y - 5) := by omega
    have s := sides_ne emb C hE e e' (by have := ne_spec n; show x - 5 ≠ y - 5; omega)
    intro t ht
    rw [hx', hy', C.link, C.link]
    change sd i (x - 5) ≠ sd i (y - 5) at s
    cases a : sd i (x - 5) <;> cases b : sd i (y - 5) <;> simp [a, b] at s <;> simp [endp] <;> omega

theorem sgl_spec {M : Chains G} {S E f sd con P} (ns : ¬ Split M) (emb : Emb M.toSys S E f)
    (C : Con M S E f sd con) (hP : P.all (pairB S E) = true)
    (hE : E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S)) = true) {i r}
    (h : sgl S E P i r = true) : i < S.length ∧ M.len (f i) = 0 := by
  simp only [sgl, len_eq, Bool.and_eq_true, Nat.blt, Nat.ble_eq] at h
  obtain ⟨hi, h⟩ := h
  refine ⟨hi, ?_⟩
  apply Classical.byContradiction
  intro pos
  have pos : 0 < M.len (f i) := Nat.pos_of_ne_zero pos
  have has : ∀ {c : Fin 5} {p}, M.at_ (f i) c = some p → tb (get S i) c.val = true := by
    intro c p a
    rw [tb_eq, ← emb.supp i hi c]; simp [Chains.toSys, a]
  cases e0 : Nat.beq (get r 0) 0
  · cases e1 : Nat.beq (get r 0) 1
    · -- the end carrying the link has a colour
      simp only [e0, e1, cond_false, Bool.and_eq_true] at h
      obtain ⟨c, a⟩ := M.marked (f i) (endp (M.len (f i)) (sd i (get r 1))) (by
        cases sd i (get r 1) <;> simp [endp])
      have t := has a
      have := allB_spec h.2 c.val c.isLt
      simp only [t, Bool.not_true, Bool.false_or] at this
      have F := full_spec ns emb C hP hE hi this
      have a' := C.col i c hi t
      rw [a] at a'
      have e := Option.some.inj a'
      have F := F 0 pos
      rw [show Nat.add 5 (get r 1) = 5 + get r 1 from rfl, C.link, ← e] at F
      omega
    · simp only [e0, e1, cond_false, cond_true, Bool.and_eq_true] at h
      have F1 := full_spec ns emb C hP hE hi h.1
      have F2 := full_spec ns emb C hP hE hi h.2.1
      have F3 := full_spec ns emb C hP hE hi h.2.2
      have a1 := F1 0 pos; have a2 := F2 0 pos; have a3 := F3 0 pos
      omega
  · simp only [e0, cond_true] at h
    have h := allB_spec h
    obtain ⟨c, a⟩ := M.marked (f i) 0 (Nat.zero_le _)
    obtain ⟨d, b⟩ := M.marked (f i) (M.len (f i)) (Nat.le_refl _)
    have hc := h c.val c.isLt
    have hd := h d.val d.isLt
    simp only [has a, has b, Bool.not_true, Bool.or_false, Nat.beq_eq] at hc hd
    have : c = d := Fin.ext (hc.trans hd.symm)
    subst this
    rw [a] at b
    have := Option.some.inj b
    omega

/-- Common part of the counting leaves. -/
noncomputable def baseB (S : List Nat) (E : List (Nat × Nat)) (P : List (List Nat)) : Bool :=
  P.all (pairB S E) && E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S))
def nF (a b : Fin 5) : Bool := ne a.val b.val
theorem nF_spec {a b : Fin 5} (h : nF a b = true) : a ≠ b := fun e => ne_spec h (congrArg _ e)

theorem single_at {M : Chains G} {S E f i} {c : Fin 5} (emb : Emb M.toSys S E f) (hi : i < S.length)
    (z : M.len (f i) = 0) (t : tb (get S i) c.val = true) : M.at_ (f i) c = some 0 := by
  obtain ⟨p, a⟩ := emb.at_ hi t
  have := M.pos_le a
  have : p = 0 := by omega
  exact this ▸ a

theorem single_occ {M : Chains G} {S E f i j} (emb : Emb M.toSys S E f) (h : memE i j E = true) :
    (∃ h r, M.lk (f i) false h r) ∨ (∃ h r, M.lk (f i) true h r) := by
  obtain ⟨s, r, L⟩ := emb.mem h
  cases s
  · exact .inl ⟨_, _, L⟩
  · exact .inr ⟨_, _, L⟩

/-- A single mark with three colours and a link. -/
theorem sruleS3 {S E} (P : List (List Nat)) (i : Nat) (r : List Nat) (a b c : Fin 5) (l : Nat)
    (h : (baseB S E P && (sgl S E P i r && (tb (get S i) a.val && (tb (get S i) b.val &&
      (tb (get S i) c.val && (memE i l E && (nF a b && (nF b c && nF a c)))))))) = true) :
    RefS.{u} S E := by
  intro G M hp hq ns f emb
  simp only [baseB, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hE⟩, s, ta, tb', tc, m, n1, n2, n3⟩ := h
  obtain ⟨sd, con, C⟩ := exists_con emb
  obtain ⟨hi, z⟩ := sgl_spec ns emb C hP hE s
  refine M.deg3 (nF_spec n1) (nF_spec n2) (nF_spec n3) (single_at emb hi z ta)
    (single_at emb hi z tb') (single_at emb hi z tc) ?_
  rcases single_occ emb m with h | h
  · exact .inl (.inr h)
  · exact .inr (.inr h)

/-- Two single marks sharing two colours. -/
theorem sruleH2 {S E} (P : List (List Nat)) (i j : Nat) (r t : List Nat) (a b : Fin 5)
    (h : (baseB S E P && (sgl S E P i r && (sgl S E P j t && (ne i j && (tb (get S i) a.val &&
      (tb (get S i) b.val && (tb (get S j) a.val && (tb (get S j) b.val && nF a b)))))))) = true) :
    RefS.{u} S E := by
  intro G M hp hq ns f emb
  simp only [baseB, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hE⟩, s, s', n, t1, t2, t3, t4, n1⟩ := h
  obtain ⟨sd, con, C⟩ := exists_con emb
  obtain ⟨hi, z⟩ := sgl_spec ns emb C hP hE s
  obtain ⟨hj, z'⟩ := sgl_spec ns emb C hP hE s'
  exact ne_spec n (emb.inj _ _ hi hj (M.host2 (nF_spec n1) (single_at emb hi z t1)
    (single_at emb hi z t2) (single_at emb hj z' t3) (single_at emb hj z' t4)))

/-- Three single marks carrying the three pairs of three colours. -/
theorem sruleH3 {S E} (P : List (List Nat)) (i j k : Nat) (r t q : List Nat) (a b c : Fin 5)
    (h : (baseB S E P && (sgl S E P i r && (sgl S E P j t && (sgl S E P k q && (ne i j && (ne j k &&
      (ne i k && (tb (get S i) a.val && (tb (get S i) b.val && (tb (get S j) b.val &&
      (tb (get S j) c.val && (tb (get S k) a.val && (tb (get S k) c.val && (nF a b && (nF b c &&
      nF a c))))))))))))))) = true) : RefS.{u} S E := by
  intro G M hp hq ns f emb
  simp only [baseB, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hE⟩, s, s', s'', ij, jk, ik, t1, t2, t3, t4, t5, t6, n1, n2, n3⟩ := h
  obtain ⟨sd, con, C⟩ := exists_con emb
  obtain ⟨hi, z⟩ := sgl_spec ns emb C hP hE s
  obtain ⟨hj, z'⟩ := sgl_spec ns emb C hP hE s'
  obtain ⟨hk, z''⟩ := sgl_spec ns emb C hP hE s''
  have n : ∀ {a b}, a < S.length → b < S.length → ne a b = true → f a ≠ f b :=
    fun ha hb n e => ne_spec n (emb.inj _ _ ha hb e)
  exact M.host3 (nF_spec n1) (nF_spec n2) (nF_spec n3) (single_at emb hi z t1) (single_at emb hi z t2)
    (single_at emb hj z' t3) (single_at emb hj z' t4) (single_at emb hk z'' t5) (single_at emb hk z'' t6)
    (n hi hj ij) (n hj hk jk) (n hi hk ik)

/-! ### Colour renaming, group reordering, and weakening -/

def Chains.perm (M : Chains G) (r s : Fin 5 → Fin 5) (h : ∀ c, r (s c) = c)
    (inj : ∀ a b, r a = r b → a = b) : Chains G where
  len := M.len
  at_ g c := M.at_ g (r c)
  lk := M.lk
  pos_le := M.pos_le
  marked g i hi := by obtain ⟨c, a⟩ := M.marked g i hi; exact ⟨s c, by rw [h]; exact a⟩
  symm := M.symm
  noself := M.noself
  one := M.one
  deg2 n := M.deg2 (fun e => n (inj _ _ e))
  deg3 a b c := M.deg3 (fun e => a (inj _ _ e)) (fun e => b (inj _ _ e)) (fun e => c (inj _ _ e))
  host2 n := M.host2 (fun e => n (inj _ _ e))
  host3 a b c := M.host3 (fun e => a (inj _ _ e)) (fun e => b (inj _ _ e)) (fun e => c (inj _ _ e))

def Wit.map (r : Fin 5 → Fin 5) : Wit → Wit
  | .col c => .col (r c)
  | .lk s t => .lk s t

theorem samecol_map {r : Fin 5 → Fin 5} (inj : ∀ a b, r a = r b → a = b) {v w}
    (h : ¬ SameCol v w) : ¬ SameCol (v.map r) (w.map r) := by
  rintro ⟨c, a, b⟩
  cases v <;> cases w <;> simp only [Wit.map, Wit.col.injEq, reduceCtorEq] at a b
  exact h ⟨_, rfl, by rw [inj _ _ (b.trans a.symm)]⟩

theorem step_map {M : Chains G} {r s h inj w x y p q} (H : StepAt (M.perm r s h inj) w x y p q) :
    StepAt M (w.map r) x y p q := by
  cases w <;> exact H

theorem split_perm {M : Chains G} {r s h inj} (H : Split (M.perm r s h inj)) : Split M := by
  obtain ⟨T, T', d, g, i, hi, a, b⟩ := H
  exact ⟨⟨T.a, T.b, T.c, T.u.map r, T.v.map r, T.w.map r, T.pa, T.qa, T.pb, T.qb, T.pc, T.qc, T.ab, T.bc,
      T.ac, step_map T.su, step_map T.sv, step_map T.sw, samecol_map inj T.uv, samecol_map inj T.vw,
      samecol_map inj T.wu⟩,
    ⟨T'.a, T'.b, T'.c, T'.u.map r, T'.v.map r, T'.w.map r, T'.pa, T'.qa, T'.pb, T'.qb, T'.pc, T'.qc,
      T'.ab, T'.bc, T'.ac, step_map T'.su, step_map T'.sv, step_map T'.sw, samecol_map inj T'.uv,
      samecol_map inj T'.vw, samecol_map inj T'.wu⟩, d, g, i, hi, a, b⟩

theorem sruleR {S E S' E'} (σ : List Nat) (r s : List (Fin 5))
    (h : checkR S E S' E' σ r s = true) (k : RefS.{u} S' E') : RefS.{u} S E := by
  intro G M hp hq ns f emb
  simp only [checkR, len_eq, tb_eq, Bool.and_eq_true] at h
  obtain ⟨⟨hrs, hS⟩, hE⟩ := h
  have hrs := all5_spec hrs
  have rs : ∀ c, fn r (fn s c) = c := fun c => by
    have := hrs c; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact Fin.ext this.1
  have sr : ∀ c, fn s (fn r c) = c := fun c => by
    have := hrs c; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact Fin.ext this.2
  have rinj : ∀ a b, fn r a = fn r b → a = b := fun a b e => by rw [← sr a, ← sr b, e]
  have hS := allB_spec hS
  have bd : ∀ j, j < S'.length → get σ j < S.length := fun j hj => by
    have := hS j hj; simp only [Bool.and_eq_true] at this; simpa [Nat.blt] using this.1.1
  have ds : ∀ j, j < S'.length → ∀ i, i < j → get σ j ≠ get σ i := fun j hj i hi => by
    have := hS j hj; simp only [Bool.and_eq_true] at this; exact ne_spec (allB_spec this.1.2 i hi)
  refine k G (M.perm (fn r) (fn s) rs rinj) ?_ ?_ (fun h => ns (split_perm h))
    (fun j => f (get σ j)) ⟨?_, ?_, ?_⟩
  · intro l nd pw
    refine hp l nd (pw.imp ?_)
    rintro x y h (⟨c, a, b⟩ | L)
    · exact h (.inl ⟨fn s c, by simpa [Chains.toSys, Chains.perm, rs] using a,
        by simpa [Chains.toSys, Chains.perm, rs] using b⟩)
    · exact h (.inr L)
  · intro l val cov
    have := hq (l.map fun | .col c => .col (fn r c) | .link x y => .link x y | .one x => .one x) ?_ ?_
    · simpa using this
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      cases y with
      | link a b => exact val _ hy
      | _ => trivial
    · intro g
      obtain ⟨y, hy, c⟩ := cov g
      refine ⟨_, List.mem_map.2 ⟨y, hy, rfl⟩, ?_⟩
      cases y <;> exact c
  · intro j hj c
    have := hS j hj; simp only [Bool.and_eq_true] at this
    rw [beqB_spec (all5_spec this.2 c)]; exact emb.supp _ (bd j hj) _
  · intro i j hi hj e
    have e := emb.inj _ _ (bd i hi) (bd j hj) e
    rcases Nat.lt_trichotomy i j with l | l | l
    · exact absurd e.symm (ds j hj i l)
    · exact l
    · exact absurd e (ds i hi j l)
  · intro a b hab
    exact emb.mem (List.all_eq_true.1 hE _ hab)

/-- A refutation of the empty record proves the split lemma. -/
theorem split_of_root (h : RefS.{u} [] []) (M : Chains G) (hp : PackLE M.toSys 1)
    (hq : CoverGE M.toSys 3) : Split M := by
  apply Classical.byContradiction
  intro ns
  by_cases ne : Nonempty G
  · obtain ⟨g⟩ := ne
    exact h G M hp hq ns (fun _ => g)
      ⟨fun i hi => absurd hi (by simp), fun i j hi => absurd hi (by simp), fun a b m => by cases m⟩
  · have := hq [] (by simp) (fun g => absurd ⟨g⟩ ne)
    simp at this

end Tuza
