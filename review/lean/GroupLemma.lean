/-
Five-colour group lemma (Five.tex, Lemma 6): definitions, statement vocabulary, and
soundness of the refutation rules. Core Lean only; no Mathlib, no axioms added.
-/
namespace Tuza
universe u

/-- A family of groups `G` with supports on five colours and links of maximum degree two.
`G` may be any type: no bound on the number of groups, and supports may repeat. -/
structure Sys (G : Type u) where
  has : G → Fin 5 → Bool
  link : G → G → Prop
  nonempty : ∀ g, ∃ c, has g c = true
  symm : ∀ {a b}, link a b → link b a
  irrefl : ∀ a, ¬ link a a
  deg : ∀ {a b c d}, link a b → link a c → link a d → b = c ∨ b = d ∨ c = d

variable {G : Type u}

/-- Two groups conflict if they share a colour or are linked. -/
def Conflict (M : Sys G) (x y : G) : Prop :=
  (∃ c, M.has x c = true ∧ M.has y c = true) ∨ M.link x y

/-- Every conflict-free family has at most `p` members. -/
def PackLE (M : Sys G) (p : Nat) : Prop :=
  ∀ l : List G, l.Nodup → l.Pairwise (fun x y => ¬ Conflict M x y) → l.length ≤ p

/-- Unit-cost resources: a whole colour class, a link, or a single group. -/
inductive Res (G : Type u) where
  | col (c : Fin 5) | link (x y : G) | one (x : G)

def Res.Valid (M : Sys G) : Res G → Prop
  | .link x y => M.link x y
  | _ => True

def Res.Covers (M : Sys G) : Res G → G → Prop
  | .col c, g => M.has g c = true
  | .link x y, g => g = x ∨ g = y
  | .one x, g => g = x

/-- Every cover by valid resources costs at least `q`. -/
def CoverGE (M : Sys G) (q : Nat) : Prop :=
  ∀ rs : List (Res G), (∀ r ∈ rs, r.Valid M) → (∀ g, ∃ r ∈ rs, r.Covers M g) → q ≤ rs.length

/-- `some c` witnesses a step by colour `c`; `none` by the link of that very pair. -/
def StepOK (M : Sys G) (w : Option (Fin 5)) (x y : G) : Prop :=
  match w with
  | some c => M.has x c = true ∧ M.has y c = true
  | none => M.link x y

/-- Consecutive witnesses differ. In a simple cycle of length at least three two consecutive
links join different pairs, so they are automatically different resources. -/
def Compat (w w' : Option (Fin 5)) : Prop := w = none ∨ w ≠ w'

/-- `x 0, …, x (k-1)` is a simple cycle of groups with consecutive witnesses distinct,
including at closure. -/
def WCycle (M : Sys G) (k : Nat) (x : Nat → G) : Prop :=
  3 ≤ k ∧ (∀ i j, i < k → j < k → x i = x j → i = j) ∧
  ∃ w : Nat → Option (Fin 5), ∀ i, i < k →
    StepOK M (w i) (x i) (x ((i+1) % k)) ∧ Compat (w i) (w ((i+1) % k))

inductive Shape where
  | one (k : Nat) | two (k l : Nat)
deriving DecidableEq

def Realizes (M : Sys G) : Shape → Prop
  | .one k => ∃ x, WCycle M k x
  | .two k l => ∃ x y, WCycle M k x ∧ WCycle M l y ∧ ∀ i j, i < k → j < l → x i ≠ y j

/-! ### Partial records and refutations -/

/-- Lazy conjunction and disjunction by one recursor step. -/
noncomputable abbrev band (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
noncomputable abbrev bor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a
theorem band_eq (a b) : band a b = (a && b) := by cases a <;> rfl
theorem bor_eq (a b) : bor a b = (a || b) := by cases a <;> rfl

/-- Entry `i`, or `0` past the end. The functions below use recursors directly, since the
kernel evaluates these far faster than compiled structural recursion. -/
noncomputable def get (S : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun a _ ih i => Nat.rec (motive := fun _ => Nat) a (fun i _ => ih i) i) S

theorem get_append_left {S T : List Nat} {i} (h : i < S.length) : get (S ++ T) i = get S i := by
  induction S generalizing i with
  | nil => simp at h
  | cons a S ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using h)

theorem get_append_len {S : List Nat} {m} : get (S ++ [m]) S.length = m := by
  induction S with
  | nil => rfl
  | cons a S ih => exact ih

/-- `Nat.testBit`, phrased with kernel-accelerated operations only. -/
def tb (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem tb_eq (m i : Nat) : tb m i = m.testBit i := by
  have h : Nat.land (Nat.shiftRight m i) 1 = (m >>> i) % 2 := Nat.and_one_is_mod _
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, tb, h]
  cases e : Nat.beq (m >>> i % 2) 1
  · symm; rw [decide_eq_false_iff_not]; exact Nat.ne_of_beq_eq_false e
  · symm; rw [decide_eq_true_eq]; exact Nat.eq_of_beq_eq_true e

noncomputable def len (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
theorem len_cons (a l) : len (a :: l) = Nat.succ (len l) := rfl
theorem len_eq (l : List Nat) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [len_cons, ih]

noncomputable def anyC (m : Nat) (l : List (Fin 5)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun c _ ih => bor (tb m c.val) ih) l
theorem anyC_cons (m a l) : anyC m (a :: l) = (tb m a.val || anyC m l) := bor_eq _ _
theorem anyC_eq (m : Nat) (l) : anyC m l = l.any (fun c => m.testBit c.val) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [anyC_cons, ih, tb_eq]

def all5 (p : Fin 5 → Bool) : Bool :=
  p ⟨0, by decide⟩ && (p ⟨1, by decide⟩ && (p ⟨2, by decide⟩ && (p ⟨3, by decide⟩ && p ⟨4, by decide⟩)))
theorem all5_spec {p} (h : all5 p = true) (c : Fin 5) : p c = true := by
  simp only [all5, Bool.and_eq_true] at h
  match c with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2.1
  | 3 => exact h.2.2.2.1
  | 4 => exact h.2.2.2.2

def beqB : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false
theorem beqB_spec {a b} (h : beqB a b = true) : a = b := by cases a <;> cases b <;> first | rfl | cases h

structure Emb (M : Sys G) (S : List Nat) (E : List (Nat × Nat)) (f : Nat → G) : Prop where
  supp : ∀ i, i < S.length → ∀ c : Fin 5, M.has (f i) c = (get S i).testBit c.val
  inj : ∀ i j, i < S.length → j < S.length → f i = f j → i = j
  edge : ∀ a b, (a, b) ∈ E → M.link (f a) (f b)

/-- The record `(S,E)` embeds in no counterexample to the row `(p, q, gs)`. -/
def Refuted (p q : Nat) (gs : List Shape) (S : List Nat) (E : List (Nat × Nat)) : Prop :=
  ∀ (G : Type u) (M : Sys G), PackLE M p → CoverGE M q → (∀ s ∈ gs, ¬ Realizes M s) →
    ∀ f : Nat → G, Emb M S E f → False

/-! ### Boolean checks, written for cheap kernel evaluation -/

noncomputable def allB (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n ih => band (p n) ih) n
theorem allB_zero (p) : allB 0 p = true := rfl
theorem allB_succ (n p) : allB (n+1) p = (p n && allB n p) := band_eq _ _

theorem allB_spec {n p} (h : allB n p = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allB_succ, Bool.and_eq_true] at h
    intro i hi
    by_cases e : i = n
    · exact e ▸ h.1
    · exact ih h.2 i (by omega)

noncomputable def memE (a b : Nat) (E : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun e _ ih =>
    bor (band (Nat.beq a e.1) (Nat.beq b e.2)) (bor (band (Nat.beq a e.2) (Nat.beq b e.1)) ih)) E
theorem memE_cons (a b x y l) : memE a b ((x, y) :: l) =
    ((Nat.beq a x && Nat.beq b y) || ((Nat.beq a y && Nat.beq b x) || memE a b l)) := by
  simp only [← band_eq, ← bor_eq]; rfl

theorem memE_spec {a b E} (h : memE a b E = true) : (a, b) ∈ E ∨ (b, a) ∈ E := by
  induction E with
  | nil => cases h
  | cons e l ih =>
    obtain ⟨x, y⟩ := e
    simp only [memE_cons, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · simp
    · simp
    · rcases ih h with h | h <;> simp [h]

theorem Emb.mem {M : Sys G} {S E f a b} (h : Emb M S E f) (m : memE a b E = true) :
    M.link (f a) (f b) := by
  rcases memE_spec m with m | m
  · exact h.edge _ _ m
  · exact M.symm (h.edge _ _ m)

noncomputable def memN (a : Nat) (l : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ ih => bor (Nat.beq a x) ih) l
theorem memN_cons (a x l) : memN a (x :: l) = (Nat.beq a x || memN a l) := bor_eq _ _

theorem memN_spec {a l} (h : memN a l = true) : a ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [memN_cons, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with rfl | h
    · simp
    · simp [ih h]

def ne (a b : Nat) : Bool := !(Nat.beq a b)
theorem ne_spec {a b} (h : ne a b = true) : a ≠ b := by
  intro e; subst e; simp [ne] at h

def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllP P l

theorem AllP_spec {α : Type} {P : α → Prop} {l : List α} (h : AllP P l) : ∀ a ∈ l, P a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b l ih =>
    intro a ha
    cases ha with
    | head => exact h.1
    | tail _ ha => exact ih h.2 a ha

/-! ### Rule I: an independent `(p+1)`-tuple must acquire a link -/

/-- `x` already has two recorded neighbours other than `y`. -/
noncomputable def sat (n : Nat) (E : List (Nat × Nat)) (x y : Nat) : Bool :=
  !(allB n fun a => !(ne a y && memE x a E && !(allB n fun b => !(ne b y && ne a b && memE x b E))))

theorem not_allB {n p} (h : (!(allB n p)) = true) : ∃ i, i < n ∧ p i = false := by
  induction n with
  | zero => simp [allB_zero] at h
  | succ n ih =>
    simp only [allB_succ, Bool.not_and, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, by simpa using h⟩
    · obtain ⟨i, hi, h⟩ := ih h; exact ⟨i, by omega, h⟩

theorem sat_spec {M : Sys G} {S E f x y} (h : Emb M S E f) (hy : y < S.length)
    (s : sat S.length E x y = true) : ¬ M.link (f x) (f y) := by
  intro L
  obtain ⟨a, ha, s⟩ := not_allB s
  simp only [Bool.not_eq_false', Bool.and_eq_true] at s
  obtain ⟨⟨nay, ea⟩, s⟩ := s
  obtain ⟨b, hb, s⟩ := not_allB s
  simp only [Bool.not_eq_false', Bool.and_eq_true] at s
  obtain ⟨⟨nby, nab⟩, eb⟩ := s
  rcases M.deg L (h.mem ea) (h.mem eb) with e | e | e
  · exact ne_spec nay (h.inj _ _ ha hy e.symm)
  · exact ne_spec nby (h.inj _ _ hb hy e.symm)
  · exact ne_spec nab (h.inj _ _ ha hb e)

def pwB (r : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: l => l.all (r a) && pwB r l

theorem pwB_spec {r l} (h : pwB r l = true) : l.Pairwise (fun a b => r a b = true) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    simp only [pwB, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (ih h.2)

noncomputable def checkI (p : Nat) (S : List Nat) (E : List (Nat × Nat)) (ids : List Nat)
    (kids : List (Nat × Nat)) : Bool :=
  Nat.beq ids.length (p+1) && ids.all (fun i => Nat.blt i (len S)) &&
  pwB (fun x y => ne x y && Nat.beq (Nat.land (get S x) (get S y)) 0 &&
    (sat (len S) E x y || sat (len S) E y x || memE x y kids)) ids

theorem land_zero {a b c : Nat} (h : Nat.land a b = 0) (x : a.testBit c = true)
    (y : b.testBit c = true) : False := by
  have : (a &&& b).testBit c = true := by simp [Nat.testBit_and, x, y]
  have e : a &&& b = 0 := h
  simp [e] at this

theorem ruleI {p q gs S E} (ids : List Nat) (kids : List (Nat × Nat))
    (h : checkI p S E ids kids = true)
    (k : AllP (fun e => Refuted.{u} p q gs S (e :: E)) kids) : Refuted.{u} p q gs S E := by
  intro G M hp hq hg f emb
  simp only [checkI, len_eq, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨hl, hb⟩, hw⟩ := h
  have hb : ∀ i ∈ ids, i < S.length := fun i hi => by simpa [Nat.blt] using hb i hi
  have hw := pwB_spec hw
  have kid : ∀ a b, (a, b) ∈ kids → ¬ M.link (f a) (f b) := by
    intro a b m L
    refine AllP_spec k _ m G M hp hq hg f ⟨emb.supp, emb.inj, ?_⟩
    intro c d m
    cases m with
    | head => exact L
    | tail _ m => exact emb.edge _ _ m
  have key : ids.Pairwise (fun x y => f x ≠ f y ∧ ¬ Conflict M (f x) (f y)) := by
    refine List.Pairwise.imp_of_mem ?_ hw
    intro x y hx hy r
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at r
    obtain ⟨⟨n, z⟩, r⟩ := r
    refine ⟨fun e => ne_spec n (emb.inj _ _ (hb _ hx) (hb _ hy) e), ?_⟩
    rintro (⟨c, a, b⟩ | L)
    · rw [emb.supp _ (hb _ hx)] at a
      rw [emb.supp _ (hb _ hy)] at b
      exact land_zero z a b
    · rcases r with (r | r) | r
      · exact sat_spec emb (hb _ hy) r L
      · exact sat_spec emb (hb _ hx) r (M.symm L)
      · rcases memE_spec r with r | r
        · exact kid _ _ r L
        · exact kid _ _ r (M.symm L)
  have := hp (ids.map f) (List.pairwise_map.2 (key.imp fun h => h.1))
    (List.pairwise_map.2 (key.imp fun h => h.2))
  simp [hl] at this
  omega

/-! ### Rule C: a cheap cover forces a new group avoiding the colours paid for -/

noncomputable def checkC (q : Nat) (S : List Nat) (E : List (Nat × Nat)) (cs : List (Fin 5))
    (ps : List (Nat × Nat)) (sg : List Nat) (kids : List Nat) : Bool :=
  Nat.blt (cs.length + ps.length + sg.length) q &&
  ps.all (fun e => memE e.1 e.2 E) &&
  allB (len S) (fun i => anyC (get S i) cs ||
    ps.any (fun e => Nat.beq i e.1 || Nat.beq i e.2) || memN i sg) &&
  allB 32 (fun m => Nat.beq m 0 || anyC m cs || memN m kids)

theorem exists_mask (h : Fin 5 → Bool) : ∃ m, m < 32 ∧ ∀ c : Fin 5, h c = m.testBit c.val := by
  have key : ∀ a b c d e : Bool, ∃ m, m < 32 ∧ (a = m.testBit 0 ∧ b = m.testBit 1 ∧
      c = m.testBit 2 ∧ d = m.testBit 3 ∧ e = m.testBit 4) := by decide
  obtain ⟨m, hm, h0, h1, h2, h3, h4⟩ := key (h 0) (h 1) (h 2) (h 3) (h 4)
  refine ⟨m, hm, fun c => ?_⟩
  match c with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

theorem ruleC {p q gs S E} (cs : List (Fin 5)) (ps : List (Nat × Nat)) (sg kids : List Nat)
    (h : checkC q S E cs ps sg kids = true)
    (k : AllP (fun m => Refuted.{u} p q gs (S ++ [m]) E) kids)
    (hE : E.all (fun e => Nat.blt e.1 (len S) && Nat.blt e.2 (len S)) = true) :
    Refuted.{u} p q gs S E := by
  intro G M hp hq hg f emb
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
    refine AllP_spec k m mk G M hp hq hg f' ⟨?_, ?_, ?_⟩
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

/-! ### Rule L: the required cycles are present -/

noncomputable def cycB (S : List Nat) (E : List (Nat × Nat)) (k : Nat) (xs ws : List Nat) : Bool :=
  Nat.ble 3 k &&
  allB k (fun i => Nat.blt (get xs i) (len S) &&
    allB i (fun j => ne (get xs i) (get xs j)) &&
    (Nat.ble 5 (get ws i) || ne (get ws i) (get ws (Nat.mod (Nat.succ i) k))) &&
    (match Nat.blt (get ws i) 5 with
     | true => tb (get S (get xs i)) (get ws i) && tb (get S (get xs (Nat.mod (Nat.succ i) k))) (get ws i)
     | false => memE (get xs i) (get xs (Nat.mod (Nat.succ i) k)) E))

theorem mod_eq (i k : Nat) : Nat.mod (Nat.succ i) k = (i+1) % k := rfl

def dec (w : Nat) : Option (Fin 5) := if h : w < 5 then some ⟨w, h⟩ else none

theorem cycB_spec {M : Sys G} {S E f k xs ws} (emb : Emb M S E f)
    (h : cycB S E k xs ws = true) : WCycle M k (fun i => f (get xs i)) := by
  simp only [cycB, len_eq, tb_eq, mod_eq, Bool.and_eq_true] at h
  obtain ⟨h3, h⟩ := h
  have h3 : 3 ≤ k := by simpa using h3
  have h := allB_spec h
  have bd : ∀ i, i < k → get xs i < S.length := by
    intro i hi; have := h i hi
    simp only [Bool.and_eq_true] at this
    simpa [Nat.blt] using this.1.1.1
  have ds : ∀ i, i < k → ∀ j, j < i → get xs i ≠ get xs j := by
    intro i hi j hj; have := h i hi
    simp only [Bool.and_eq_true] at this
    exact ne_spec (allB_spec this.1.1.2 j hj)
  refine ⟨h3, ?_, fun i => dec (get ws i), ?_⟩
  · intro i j hi hj e
    have e := emb.inj _ _ (bd i hi) (bd j hj) e
    rcases Nat.lt_trichotomy i j with l | l | l
    · exact absurd e.symm (ds j hj i l)
    · exact l
    · exact absurd e (ds i hi j l)
  · intro i hi
    have hi' : (i+1) % k < k := Nat.mod_lt _ (by omega)
    have := h i hi
    simp only [Bool.and_eq_true, Bool.or_eq_true] at this
    obtain ⟨⟨_, c⟩, s⟩ := this
    constructor
    · by_cases w : get ws i < 5
      · have w' : Nat.blt (get ws i) 5 = true := by simp only [Nat.blt, Nat.ble_eq]; omega
        simp only [w', Bool.and_eq_true] at s
        simp only [dec, w, dif_pos, StepOK]
        exact ⟨(emb.supp _ (bd i hi) ⟨_, w⟩).trans s.1, (emb.supp _ (bd _ hi') ⟨_, w⟩).trans s.2⟩
      · have w' : Nat.blt (get ws i) 5 = false := by
          simp only [Nat.blt, Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
        simp only [w'] at s
        simp only [dec, w, dif_neg, not_false_eq_true, StepOK]
        exact emb.mem s
    · rcases c with c | c
      · have : ¬ get ws i < 5 := by have : 5 ≤ get ws i := by simpa using c
                                    omega
        exact .inl (by simp [dec, this])
      · by_cases w : get ws i < 5
        · right; intro e
          have n := ne_spec c
          by_cases w2 : get ws ((i+1) % k) < 5
          · simp [dec, w, w2] at e; exact n e
          · simp [dec, w, w2] at e
        · exact .inl (by simp [dec, w])

theorem ruleL1 {p q gs S E} (k : Nat) (xs ws : List Nat) (m : Shape.one k ∈ gs)
    (h : cycB S E k xs ws = true) : Refuted.{u} p q gs S E := by
  intro G M _ _ hg f emb
  exact hg _ m ⟨_, cycB_spec emb h⟩

theorem ruleL2 {p q gs S E} (k l : Nat) (xs ws ys zs : List Nat) (m : Shape.two k l ∈ gs)
    (h : (cycB S E k xs ws && cycB S E l ys zs &&
      allB k (fun i => Nat.blt (get xs i) (len S) && allB l (fun j => Nat.blt (get ys j) (len S)
        && ne (get xs i) (get ys j)))) = true) : Refuted.{u} p q gs S E := by
  intro G M _ _ hg f emb
  simp only [len_eq, Bool.and_eq_true] at h
  refine hg _ m ⟨_, _, cycB_spec emb h.1.1, cycB_spec emb h.1.2, ?_⟩
  intro i j hi hj e
  have a := allB_spec h.2 i hi
  simp only [Bool.and_eq_true] at a
  have b := allB_spec a.2 j hj
  simp only [Bool.and_eq_true] at b
  exact ne_spec b.2 (emb.inj _ _ (by simpa [Nat.blt] using a.1) (by simpa [Nat.blt] using b.1) e)

/-! ### Rule R: colour renaming, group reordering, and weakening -/

def Sys.perm (M : Sys G) (r s : Fin 5 → Fin 5) (h : ∀ c, r (s c) = c) : Sys G where
  has g c := M.has g (r c)
  link := M.link
  nonempty g := by obtain ⟨c, hc⟩ := M.nonempty g; exact ⟨s c, by rw [h]; exact hc⟩
  symm := M.symm
  irrefl := M.irrefl
  deg := M.deg

theorem perm_cycle {M : Sys G} {r s : Fin 5 → Fin 5} (h : ∀ c, r (s c) = c)
    (inj : ∀ a b, r a = r b → a = b) {k x} (c : WCycle (M.perm r s h) k x) : WCycle M k x := by
  obtain ⟨a, b, w, hw⟩ := c
  refine ⟨a, b, fun i => (w i).map r, fun i hi => ?_⟩
  obtain ⟨st, co⟩ := hw i hi
  constructor
  · show StepOK M ((w i).map r) _ _
    cases e : w i with
    | none => rw [e] at st; exact st
    | some c => rw [e] at st; exact st
  · show Compat ((w i).map r) ((w ((i+1)%k)).map r)
    rcases co with co | co
    · exact .inl (by simp [co])
    · cases e : w i with
      | none => exact .inl rfl
      | some c =>
        right; intro z
        cases e' : w ((i+1)%k) with
        | none => rw [e'] at z; simp at z
        | some d =>
          rw [e'] at z; simp at z
          exact co (by rw [e, e', inj _ _ z])

noncomputable def fn (l : List (Fin 5)) (c : Fin 5) : Fin 5 :=
  List.rec (motive := fun _ => Nat → Fin 5) (fun _ => ⟨0, by decide⟩)
    (fun a _ ih i => Nat.rec (motive := fun _ => Fin 5) a (fun i _ => ih i) i) l c.val

noncomputable def checkR (S : List Nat) (E : List (Nat × Nat)) (S' : List Nat) (E' : List (Nat × Nat))
    (σ : List Nat) (r s : List (Fin 5)) : Bool :=
  all5 (fun c => Nat.beq (fn r (fn s c)).val c.val && Nat.beq (fn s (fn r c)).val c.val) &&
  allB (len S') (fun j => Nat.blt (get σ j) (len S) && allB j (fun i => ne (get σ j) (get σ i)) &&
    all5 (fun c => beqB (tb (get S' j) c.val) (tb (get S (get σ j)) (fn r c).val))) &&
  E'.all (fun e => memE (get σ e.1) (get σ e.2) E)

theorem ruleR {p q gs S E S' E'} (σ : List Nat) (r s : List (Fin 5))
    (h : checkR S E S' E' σ r s = true) (k : Refuted.{u} p q gs S' E') :
    Refuted.{u} p q gs S E := by
  intro G M hp hq hg f emb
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
  refine k G (M.perm (fn r) (fn s) rs) ?_ ?_ ?_ (fun j => f (get σ j)) ⟨?_, ?_, ?_⟩
  · intro l nd pw
    refine hp l nd (pw.imp ?_)
    rintro x y h (⟨c, a, b⟩ | L)
    · exact h (.inl ⟨fn s c, by simpa [Sys.perm, rs] using a, by simpa [Sys.perm, rs] using b⟩)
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
  · intro sh hs R
    refine hg sh hs ?_
    cases sh with
    | one a => obtain ⟨x, hx⟩ := R; exact ⟨x, perm_cycle rs rinj hx⟩
    | two a b =>
      obtain ⟨x, y, hx, hy, d⟩ := R
      exact ⟨x, y, perm_cycle rs rinj hx, perm_cycle rs rinj hy, d⟩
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

/-- A refutation of the empty record proves the row. -/
theorem conclude {p q gs} (hq0 : 0 < q) (h : Refuted.{u} p q gs [] []) (M : Sys G)
    (hp : PackLE M p) (hq : CoverGE M q) : ∃ s ∈ gs, Realizes M s := by
  apply Classical.byContradiction
  intro no
  have no : ∀ s ∈ gs, ¬ Realizes M s := fun s hs r => no ⟨s, hs, r⟩
  by_cases ne : Nonempty G
  · obtain ⟨g⟩ := ne
    exact h G M hp hq no (fun _ => g)
      ⟨fun i hi => absurd hi (by simp), fun i j hi => absurd hi (by simp), fun a b m => by cases m⟩
  · have := hq [] (by simp) (fun g => absurd ⟨g⟩ ne)
    simp at this; omega

end Tuza
