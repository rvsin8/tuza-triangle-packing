/-
Section 3 of Five.tex, part 1: chain systems with a finite list of active groups, odd cycles in
them, and the general transfer of cycles between two systems. Core Lean only.

A system starts as the family of triangles itself (every group is one label, `len = 0`) and is
compressed step by step: pruning, extraction of an odd cycle, shortening of an odd interval by
two labels, and fusion of two marked chains across an even interval.
-/
import SplitLemma
namespace Tuza
universe u

/-- A step of a cycle: by a colour, or by a link leaving at end `s` and entering `h` at end `r`. -/
inductive Wt (V : Type u) where
  | col (c : Fin 5) | lk (s : Bool) (h : V) (r : Bool)

/-- One visit of a cycle: enter group `g` at mark `p`, leave it at mark `q` by witness `w`. -/
structure Arc (V : Type u) where
  g : V
  p : Nat
  q : Nat
  w : Wt V

structure St (V : Type u) where
  act : List V
  len : V → Nat
  at_ : V → Fin 5 → Option Nat
  lk : V → Bool → V → Bool → Prop

variable {V : Type u}

def Unmarked (X : St V) (g : V) : Prop := X.len g = 0 ∧ ∀ c, X.at_ g c = none

/-- The axioms of `Chains`, for active groups only, except that a single position may be unmarked. -/
structure OK (X : St V) : Prop where
  nd : X.act.Nodup
  lk_act : ∀ {g s h r}, X.lk g s h r → g ∈ X.act
  pos_le : ∀ {g c i}, g ∈ X.act → X.at_ g c = some i → i ≤ X.len g
  marked : ∀ g ∈ X.act, Unmarked X g ∨ ∀ i, i ≤ X.len g → ∃ c, X.at_ g c = some i
  symm : ∀ {g s h r}, X.lk g s h r → X.lk h r g s
  noself : ∀ {g s r}, ¬ X.lk g s g r
  one : ∀ {g s h r h' r'}, X.lk g s h r → X.lk g s h' r' → h = h' ∧ r = r'
  deg2 : ∀ {g c d i}, g ∈ X.act → c ≠ d → X.at_ g c = some i → X.at_ g d = some i →
    (0 < i ∨ ∃ h r, X.lk g false h r) → (i < X.len g ∨ ∃ h r, X.lk g true h r) → False
  deg3 : ∀ {g c d e i}, g ∈ X.act → c ≠ d → d ≠ e → c ≠ e →
    X.at_ g c = some i → X.at_ g d = some i → X.at_ g e = some i →
    ((0 < i ∨ ∃ h r, X.lk g false h r) ∨ (i < X.len g ∨ ∃ h r, X.lk g true h r)) → False
  host2 : ∀ {g h c d i j}, g ∈ X.act → h ∈ X.act → c ≠ d → X.at_ g c = some i → X.at_ g d = some i →
    X.at_ h c = some j → X.at_ h d = some j → g = h
  host3 : ∀ {g h k c d e i j l}, g ∈ X.act → h ∈ X.act → k ∈ X.act → c ≠ d → d ≠ e → c ≠ e →
    X.at_ g c = some i → X.at_ g d = some i → X.at_ h d = some j → X.at_ h e = some j →
    X.at_ k c = some l → X.at_ k e = some l → g ≠ h → h ≠ k → g ≠ k → False

theorem OK.lk_act' {X : St V} (o : OK X) {g s h r} (L : X.lk g s h r) : h ∈ X.act :=
  o.lk_act (o.symm L)

/-! ### Cycles -/

def Stp (X : St V) (w : Wt V) (x : V) (p : Nat) (y : V) (q : Nat) : Prop :=
  match w with
  | .col c => x ∈ X.act ∧ y ∈ X.act ∧ X.at_ x c = some p ∧ X.at_ y c = some q
  | .lk s h r => h = y ∧ X.lk x s y r ∧ p = endp (X.len x) s ∧ q = endp (X.len y) r

/-- Two consecutive steps use the same host edge: the same colour, or a link walked back. -/
def Bad (v w : Wt V) : Prop :=
  (∃ c, v = .col c ∧ w = .col c) ∨ ∃ s h r h' t, v = .lk s h r ∧ w = .lk r h' t

/-- `b` is a legal next visit after `a`. -/
def Rel (X : St V) (a b : Arc V) : Prop := Stp X a.w a.g a.q b.g b.p ∧ ¬ Bad a.w b.w

def lst {α : Type u} (d : α) : List α → α
  | [] => d
  | a :: l => lst a l

def Run {α : Type u} (R : α → α → Prop) (a : α) : List α → Prop
  | [] => True
  | b :: l => R a b ∧ Run R b l

theorem lst_append {α : Type u} (d : α) (l m : List α) : lst d (l ++ m) = lst (lst d l) m := by
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => exact ih a

theorem run_append {α : Type u} {R : α → α → Prop} (a : α) (l m : List α) :
    Run R a (l ++ m) ↔ Run R a l ∧ Run R (lst a l) m := by
  induction l generalizing a with
  | nil => simp [Run, lst]
  | cons b l ih => simp [Run, lst, ih, and_assoc]

theorem lst_ne {α : Type u} (d e : α) {l : List α} (h : l ≠ []) : lst d l = lst e l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-- A closed walk of odd length at least three. Distinctness is part of `Sol`. -/
def Cyc (X : St V) (l : List (Arc V)) : Prop :=
  3 ≤ l.length ∧ l.length % 2 = 1 ∧ ∀ d, Run (Rel X) (lst d l) l

theorem run_next {α : Type u} {R : α → α → Prop} {a : α} {l : List α} (h : Run R a l) :
    ∀ f ∈ l, (∃ g ∈ l, R f g) ∨ f = lst a l := by
  induction l generalizing a with
  | nil => intro f hf; cases hf
  | cons b l ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · cases l with
      | nil => exact .inr rfl
      | cons c l => exact .inl ⟨c, by simp, h.2.1⟩
    · rcases ih h.2 f hf with ⟨g, hg, r⟩ | r
      · exact .inl ⟨g, by simp [hg], r⟩
      · exact .inr r

theorem Cyc.next {X : St V} {l} (h : Cyc X l) : ∀ f ∈ l, ∃ g ∈ l, Rel X f g := by
  intro f hf
  rcases run_next (h.2.2 f) f hf with r | r
  · exact r
  · cases l with
    | nil => cases hf
    | cons b l => exact ⟨b, by simp, by have := (h.2.2 f).1; rwa [lst_ne f (lst f (b :: l)) (by simp), ← r] at this⟩

/-- Marks on a visit. -/
def vm (e : Arc V) : List (V × Nat) :=
  (List.range (max e.p e.q - min e.p e.q + 1)).map fun i => (e.g, min e.p e.q + i)
/-- Even intervals traversed by a visit. -/
def gp (e : Arc V) : Nat := max e.p e.q - min e.p e.q
/-- Cost above nothing: `(k-1)/2` for a cycle on `k` groups plus the traversed baselines. -/
def cst (C : List (Arc V)) : Nat := (C.map gp).sum + C.length / 2
def cost (Cs : List (List (Arc V))) : Nat := (Cs.map cst).sum

theorem mem_vm {e : Arc V} {m : V × Nat} : m ∈ vm e ↔ m.1 = e.g ∧ min e.p e.q ≤ m.2 ∧ m.2 ≤ max e.p e.q := by
  obtain ⟨g, i⟩ := m
  simp only [vm, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, a, b⟩; exact ⟨i - min e.p e.q, by omega, rfl, by omega⟩

theorem vm_nodup (e : Arc V) : (vm e).Nodup := by
  refine List.pairwise_map.2 (List.nodup_range.imp ?_)
  intro a b h e; exact h (by simpa using e)

/-- Cycles of `X` with no common mark, and none visiting a mark twice. -/
def Sol (X : St V) (Cs : List (List (Arc V))) : Prop :=
  (∀ C ∈ Cs, Cyc X C) ∧ (Cs.flatten.flatMap vm).Nodup

theorem nodup_flatMap {α β : Type _} {f : α → List β} {l : List α} : (l.flatMap f).Nodup ↔
    (∀ a ∈ l, (f a).Nodup) ∧ l.Pairwise (fun a b => ∀ m ∈ f a, m ∉ f b) := by
  unfold List.Nodup
  rw [List.pairwise_flatMap]
  refine and_congr Iff.rfl ⟨fun h => h.imp ?_, fun h => h.imp ?_⟩
  · intro a b h m x y; exact h m x m y rfl
  · rintro a b h m x n y rfl; exact h m x y

/-- Visits sharing a mark are the same visit. -/
theorem Sol.eq_of_mark {X : St V} {Cs} (h : Sol X Cs) {e f : Arc V} (he : e ∈ Cs.flatten)
    (hf : f ∈ Cs.flatten) {m} (a : m ∈ vm e) (b : m ∈ vm f) : e = f := by
  have pw := (nodup_flatMap.1 h.2).2
  revert he hf pw
  generalize Cs.flatten = l
  intro he hf pw
  induction l with
  | nil => cases he
  | cons x l ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
    rcases List.mem_cons.1 he with h1 | h1 <;> rcases List.mem_cons.1 hf with h2 | h2
    · rw [h1, h2]
    · subst h1; exact absurd b (p1 _ h2 _ a)
    · subst h2; exact absurd a (p1 _ h1 _ b)
    · exact ih h1 h2 p2

theorem flatten_map_flatMap {α : Type u} (f : α → List α) (Cs : List (List α)) :
    (Cs.map (·.flatMap f)).flatten = Cs.flatten.flatMap f := by
  induction Cs with
  | nil => rfl
  | cons a l ih => simp [ih, List.flatMap_append]

theorem run_flatMap {α : Type u} {R R' : α → α → Prop} {f : α → List α}
    (h : ∀ a b, R' a b → (∃ c, R' b c) → ∀ d, Run R (lst d (f a)) (f b)) :
    ∀ (l : List α) (a : α), Run R' a l → (∀ b ∈ l, ∃ c, R' b c) → (∀ a, f a ≠ []) →
      ∀ d, Run R (lst d (f a)) (l.flatMap f) := by
  intro l
  induction l with
  | nil => intros; trivial
  | cons b l ih =>
    intro a r nx ne d
    rw [List.flatMap_cons, run_append]
    exact ⟨h a b r.1 (nx b (by simp)) d,
      ih b r.2 (fun x hx => nx x (by simp [hx])) ne _⟩

theorem lst_flatMap {α : Type u} {f : α → List α} (ne : ∀ a, f a ≠ []) (l : List α) (a d : α) :
    lst (lst d (f a)) (l.flatMap f) = lst d (f (lst a l)) := by
  induction l generalizing a d with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons, lst_append, lst_ne _ d (ne b)]
    exact ih b d

/-- Replacing each visit by an odd number of visits turns solutions into solutions. -/
theorem Sol.expand {X' X : St V} {Cs} (S : Sol X' Cs) (f : Arc V → List (Arc V))
    (h1 : ∀ e, (f e).length % 2 = 1)
    (h2 : ∀ a b, Rel X' a b → (∃ c, Rel X' b c) → ∀ d, Run (Rel X) (lst d (f a)) (f b))
    (h3 : ∀ e ∈ Cs.flatten, ((f e).flatMap vm).Nodup)
    (h4 : Cs.flatten.Pairwise fun a b => ∀ m ∈ (f a).flatMap vm, m ∉ (f b).flatMap vm) :
    Sol X (Cs.map (·.flatMap f)) := by
  have ne : ∀ a, f a ≠ [] := fun a e => by have := h1 a; simp [e] at this
  constructor
  · intro C hC
    obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hC
    clear hC; rename _ => hC
    obtain ⟨l3, lo, r⟩ := S.1 C hC
    have L : ∀ l : List (Arc V), l.length ≤ (l.flatMap f).length ∧
        (l.flatMap f).length % 2 = l.length % 2 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih => have := h1 a; simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    refine ⟨by have := (L C).1; omega, by rw [(L C).2]; exact lo, fun d => ?_⟩
    match C, l3 with
    | a :: l, _ =>
      have nx := (S.1 _ hC).next
      have := run_flatMap (R := Rel X) h2 (a :: l) (lst a (a :: l)) (r a)
        (fun b hb => (nx b hb).imp fun _ h => h.2) ne d
      have e := lst_flatMap ne (a :: l) a d
      rw [← e] at this
      rwa [lst_ne _ d (by simp [ne a])] at this
  · rw [flatten_map_flatMap, List.flatMap_assoc]
    exact nodup_flatMap.2 ⟨h3, h4⟩

theorem cost_expand {f : Arc V → List (Arc V)} {δ u : Arc V → Nat}
    (h1 : ∀ e, (f e).length = 1 + 2 * δ e) (Cs : List (List (Arc V)))
    (h2 : ∀ e ∈ Cs.flatten, ((f e).map gp).sum + δ e ≤ gp e + u e) :
    cost (Cs.map (·.flatMap f)) ≤ cost Cs + (Cs.flatten.map u).sum := by
  have L : ∀ l : List (Arc V), (∀ e ∈ l, ((f e).map gp).sum + δ e ≤ gp e + u e) →
      (l.flatMap f).length = l.length + 2 * (l.map δ).sum ∧
      ((l.flatMap f).map gp).sum + (l.map δ).sum ≤ (l.map gp).sum + (l.map u).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have := ih fun e he => h e (by simp [he])
      have := h1 a; have := h a (by simp)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_append,
        List.sum_append_nat, List.map_cons, List.sum_cons]
      omega
  induction Cs with
  | nil => simp [cost]
  | cons C Cs ih =>
    have a := ih fun e he => h2 e (by simp [he])
    have b := L C fun e he => h2 e (by simp [he])
    simp only [cost, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append_nat, cst] at a ⊢
    simp only [cst] at b
    omega

/-! ### Packings and covers of a system, and the property to be proved -/

def Cf (X : St V) (x y : V) : Prop :=
  (∃ c p q, X.at_ x c = some p ∧ X.at_ y c = some q) ∨ ∃ s r, X.lk x s y r

def Ind (X : St V) (I : List V) : Prop :=
  I.Nodup ∧ (∀ g ∈ I, g ∈ X.act) ∧ I.Pairwise fun x y => ¬ Cf X x y

inductive Rs (V : Type u) where
  | col (c : Fin 5) | lk (g : V) (s : Bool) (h : V) (r : Bool) | one (g : V)

def Rs.Valid (X : St V) : Rs V → Prop
  | .lk g s h r => X.lk g s h r
  | _ => True
def Rs.Cov (X : St V) : Rs V → V → Prop
  | .col c, g => ∃ p, X.at_ g c = some p
  | .lk x _ y _, g => g = x ∨ g = y
  | .one x, g => g = x

def Cvr (X : St V) (Q : List (Rs V)) : Prop :=
  (∀ r ∈ Q, r.Valid X) ∧ ∀ g ∈ X.act, ∃ r ∈ Q, r.Cov X g

/-- One unit for every even interval inside a group. -/
def base (X : St V) : Nat := (X.act.map X.len).sum

theorem Cf.symm {X : St V} (o : OK X) {x y} (h : Cf X x y) : Cf X y x := by
  rcases h with ⟨c, p, q, a, b⟩ | ⟨s, r, L⟩
  · exact .inl ⟨c, q, p, b, a⟩
  · exact .inr ⟨r, s, o.symm L⟩

/-- `Y` is obtained from `X` by compression with interval baseline `k`, extracting `h` cycles.
`pack` and `cover` are the two inequalities of Lemma 4, `ν ≥ M + a` and `τ ≤ M + h + t`; `lift` is
the lifting statement: cycles of `Y` give cycles of `X`, together with `h` more, and the cost is
the old cost plus the part of the baseline that is not still inside groups of `Y`. -/
structure Red (X Y : St V) (k h : Nat) : Prop where
  pack : ∀ I, Ind Y I → ∃ J, Ind X J ∧ J.length = I.length + k
  cover : ∀ Q, Cvr Y Q → ∃ Q', Cvr X Q' ∧ Q'.length ≤ Q.length + k + h
  lift : ∀ Cs, Sol Y Cs → ∃ Cs', Sol X Cs' ∧ Cs'.length = Cs.length + h ∧
    cost Cs' + base Y ≤ cost Cs + base X + k

theorem Red.refl (X : St V) : Red X X 0 0 :=
  ⟨fun I h => ⟨I, h, rfl⟩, fun Q h => ⟨Q, h, Nat.le_refl _⟩, fun Cs h => ⟨Cs, h, rfl, Nat.le_refl _⟩⟩

theorem Red.trans {X Y Z : St V} {k h k' h' : Nat} (a : Red X Y k h) (b : Red Y Z k' h') :
    Red X Z (k + k') (h + h') := by
  refine ⟨fun I i => ?_, fun Q q => ?_, fun Cs s => ?_⟩
  · obtain ⟨J, j, e⟩ := b.pack I i
    obtain ⟨K, l, e'⟩ := a.pack J j
    exact ⟨K, l, by omega⟩
  · obtain ⟨J, j, e⟩ := b.cover Q q
    obtain ⟨K, l, e'⟩ := a.cover J j
    exact ⟨K, l, by omega⟩
  · obtain ⟨J, j, e, c⟩ := b.lift Cs s
    obtain ⟨K, l, e', c'⟩ := a.lift J j
    exact ⟨K, l, by omega, by omega⟩

/-! ### More facts on solutions -/

theorem run_prev {α : Type u} {R : α → α → Prop} {a : α} {l : List α} (h : Run R a l) :
    ∀ f ∈ l, ∃ g, R g f := by
  induction l generalizing a with
  | nil => intro f hf; cases hf
  | cons b l ih =>
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨a, h.1⟩
    · exact ih h.2 f hf

theorem Sol.next {X : St V} {Cs} (S : Sol X Cs) {f} (hf : f ∈ Cs.flatten) :
    ∃ g ∈ Cs.flatten, Rel X f g := by
  obtain ⟨C, hC, hf⟩ := List.mem_flatten.1 hf
  obtain ⟨g, hg, r⟩ := (S.1 C hC).next f hf
  exact ⟨g, List.mem_flatten.2 ⟨C, hC, hg⟩, r⟩

theorem Sol.prev {X : St V} {Cs} (S : Sol X Cs) {f} (hf : f ∈ Cs.flatten) : ∃ g, Rel X g f := by
  obtain ⟨C, hC, hf⟩ := List.mem_flatten.1 hf
  exact run_prev ((S.1 C hC).2.2 f) f hf

theorem endp_le (n : Nat) (s : Bool) : endp n s ≤ n := by cases s <;> simp [endp]

theorem Stp.src {X : St V} (o : OK X) {w x p y q} (h : Stp X w x p y q) :
    x ∈ X.act ∧ p ≤ X.len x := by
  cases w with
  | col c => exact ⟨h.1, o.pos_le h.1 h.2.2.1⟩
  | lk s z r => obtain ⟨_, L, rfl, _⟩ := h; exact ⟨o.lk_act L, endp_le _ _⟩

theorem Stp.tgt {X : St V} (o : OK X) {w x p y q} (h : Stp X w x p y q) :
    y ∈ X.act ∧ q ≤ X.len y := by
  cases w with
  | col c => exact ⟨h.2.1, o.pos_le h.2.1 h.2.2.2⟩
  | lk s z r => obtain ⟨_, L, _, rfl⟩ := h; exact ⟨o.lk_act' L, endp_le _ _⟩

theorem Sol.act {X : St V} (o : OK X) {Cs} (S : Sol X Cs) {f} (hf : f ∈ Cs.flatten) :
    f.g ∈ X.act ∧ f.p ≤ X.len f.g ∧ f.q ≤ X.len f.g := by
  obtain ⟨_, _, r⟩ := S.next hf
  obtain ⟨_, r'⟩ := S.prev hf
  exact ⟨(r.1.src o).1, (r'.1.tgt o).2, (r.1.src o).2⟩

theorem q_mem (e : Arc V) : (e.g, e.q) ∈ vm e := mem_vm.2 ⟨rfl, by simp only []; omega, by simp only []; omega⟩
theorem p_mem (e : Arc V) : (e.g, e.p) ∈ vm e := mem_vm.2 ⟨rfl, by simp only []; omega, by simp only []; omega⟩

/-- A link is used by at most one step, in either direction. -/
theorem Sol.link_once {X : St V} {Cs} (S : Sol X Cs) {e f : Arc V} (he : e ∈ Cs.flatten)
    (hf : f ∈ Cs.flatten) {s h r h' t} (ew : e.w = .lk s h r) (fg : f.g = h) (fw : f.w = .lk r h' t) :
    False := by
  obtain ⟨e', he', st, nb⟩ := S.next he
  obtain ⟨f', _, st', _⟩ := S.next hf
  rw [ew] at st; rw [fw] at st'
  obtain ⟨h1, _, _, h3⟩ := st
  obtain ⟨_, _, h4, _⟩ := st'
  have : e' = f := by
    refine S.eq_of_mark he' hf (p_mem e') ?_
    have := q_mem f
    rwa [h4, fg, h1, ← h3] at this
  subst this
  exact nb (.inr ⟨s, h, r, h', t, ew, fw⟩)

theorem Rel.mono {X Y : St V} (h : ∀ {w x p y q}, Stp Y w x p y q → Stp X w x p y q) {a b}
    (r : Rel Y a b) : Rel X a b := ⟨h r.1, r.2⟩

theorem Run.mono {α : Type u} {R R' : α → α → Prop} (h : ∀ a b, R' a b → R a b) {a l}
    (r : Run R' a l) : Run R a l := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => exact ⟨h _ _ r.1, ih r.2⟩

/-! ### Sums over lists without repetition -/

open Classical in
theorem sum_remove (f : V → Nat) {l : List V} (nd : l.Nodup) {x} (hx : x ∈ l) :
    ((l.filter (· ≠ x)).map f).sum + f x = (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    rcases Classical.em (a = x) with rfl | h
    · have : l.filter (· ≠ a) = l := List.filter_eq_self.2 (by
        intro b hb; simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
        rintro rfl; exact n1 hb)
      rw [List.filter_cons_of_neg (by simp), this]; simp; omega
    · have := ih n2 ((List.mem_cons.1 hx).resolve_left (Ne.symm h))
      rw [List.filter_cons_of_pos (by simp [h])]; simp only [List.map_cons, List.sum_cons]; omega

open Classical in
theorem sum_remove_list (f : V → Nat) (D : List V) : ∀ {l : List V}, l.Nodup →
    D.Nodup → (∀ x ∈ D, x ∈ l) → ((l.filter (· ∉ D)).map f).sum + (D.map f).sum = (l.map f).sum := by
  induction D with
  | nil => intro l _ _ _; simp [List.filter_eq_self.2]
  | cons x D ih =>
    intro l nd dd sub
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 dd
    have a := sum_remove f nd (sub x (by simp))
    have b := ih (l := l.filter (· ≠ x)) (nd.sublist List.filter_sublist) n2 (by
      intro y hy; refine List.mem_filter.2 ⟨sub y (by simp [hy]), ?_⟩
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]
      rintro rfl; exact n1 hy)
    have e : (l.filter (· ≠ x)).filter (· ∉ D) = l.filter (· ∉ x :: D) := by
      rw [List.filter_filter]; congr 1; funext y; simp [Bool.and_comm]
    rw [e] at b; simp only [List.map_cons, List.sum_cons]; omega

/-! ### Deleting groups, possibly extracting a cycle -/

open Classical in
noncomputable def del (X : St V) (D : List V) : St V where
  act := X.act.filter (· ∉ D)
  len := X.len
  at_ := X.at_
  lk g s h r := X.lk g s h r ∧ g ∉ D ∧ h ∉ D

theorem mem_del {X : St V} {D g} : g ∈ (del X D).act ↔ g ∈ X.act ∧ g ∉ D := by
  simp [del]

theorem del_ok {X : St V} (o : OK X) (D) : OK (del X D) where
  nd := o.nd.sublist List.filter_sublist
  lk_act h := mem_del.2 ⟨o.lk_act h.1, h.2.1⟩
  pos_le h := o.pos_le (mem_del.1 h).1
  marked g h := o.marked g (mem_del.1 h).1
  symm h := ⟨o.symm h.1, h.2.2, h.2.1⟩
  noself h := o.noself h.1
  one h h' := o.one h.1 h'.1
  deg2 h n a b l r := o.deg2 (mem_del.1 h).1 n a b (l.imp id fun ⟨x, t, y⟩ => ⟨x, t, y.1⟩)
    (r.imp id fun ⟨x, t, y⟩ => ⟨x, t, y.1⟩)
  deg3 h n n' n'' a b c l := o.deg3 (mem_del.1 h).1 n n' n'' a b c
    (l.imp (·.imp id fun ⟨x, t, y⟩ => ⟨x, t, y.1⟩) (·.imp id fun ⟨x, t, y⟩ => ⟨x, t, y.1⟩))
  host2 h h' := o.host2 (mem_del.1 h).1 (mem_del.1 h').1
  host3 h h' h'' := o.host3 (mem_del.1 h).1 (mem_del.1 h').1 (mem_del.1 h'').1

theorem ind_cons {X : St V} (o : OK X) {u I} (h : Ind X I) (hu : u ∈ X.act) (n : u ∉ I)
    (c : ∀ g ∈ I, ¬ Cf X u g) : Ind X (u :: I) :=
  ⟨List.nodup_cons.2 ⟨n, h.1⟩, fun g hg => (List.mem_cons.1 hg).elim (· ▸ hu) (h.2.1 g),
    .cons c h.2.2⟩

open Classical in
/-- Delete `D ∋ u` when `u` conflicts only with members of `D`, `1 + Cs₀.length` resources cover
`D`, and the cycles `Cs₀` inside `D` cost at most one above the baseline of `D`. -/
theorem del_red {X : St V} (o : OK X) {D : List V} {u : V} (dn : D.Nodup) (ds : ∀ g ∈ D, g ∈ X.act)
    (hu : u ∈ D) (hc : ∀ g, Cf X u g → g ∈ D) (Q0 : List (Rs V)) (qv : ∀ r ∈ Q0, r.Valid X)
    (qc : ∀ g ∈ D, ∃ r ∈ Q0, r.Cov X g) (Cs0 : List (List (Arc V))) (S0 : Sol X Cs0)
    (in0 : ∀ e ∈ Cs0.flatten, e.g ∈ D) (ql : Q0.length ≤ 1 + Cs0.length)
    (c0 : cost Cs0 ≤ 1 + (D.map X.len).sum) : Red X (del X D) 1 Cs0.length := by
  refine ⟨fun I h => ?_, fun Q h => ?_, fun Cs h => ?_⟩
  · refine ⟨u :: I, ind_cons o ⟨h.1, fun g hg => (mem_del.1 (h.2.1 g hg)).1, ?_⟩ (ds u hu)
      (fun hu' => (mem_del.1 (h.2.1 u hu')).2 hu) (fun g hg c => (mem_del.1 (h.2.1 g hg)).2 (hc g c)), rfl⟩
    refine h.2.2.imp_of_mem ?_
    intro a b ha hb nc c
    refine nc (c.imp id fun ⟨s, r, l⟩ => ⟨s, r, l, ?_, ?_⟩)
    · exact (mem_del.1 (h.2.1 a ha)).2
    · exact (mem_del.1 (h.2.1 b hb)).2
  · refine ⟨Q0 ++ Q, ⟨?_, ?_⟩, by simp only [List.length_append]; omega⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact qv r hr
      · have := h.1 r hr
        cases r with
        | lk g s h r => exact this.1
        | _ => trivial
    · intro g hg
      rcases Classical.em (g ∈ D) with hD | hD
      · obtain ⟨r, hr, c⟩ := qc g hD; exact ⟨r, by simp [hr], c⟩
      · obtain ⟨r, hr, c⟩ := h.2 g (mem_del.2 ⟨hg, hD⟩)
        refine ⟨r, by simp [hr], ?_⟩
        cases r <;> exact c
  · have hS : Sol X Cs := by
      refine ⟨fun C hC => ⟨(h.1 C hC).1, (h.1 C hC).2.1, fun d => ((h.1 C hC).2.2 d).mono ?_⟩, h.2⟩
      refine fun a b r => ⟨?_, r.2⟩
      have := r.1
      revert this
      cases a.w with
      | col c => exact fun h => ⟨(mem_del.1 h.1).1, (mem_del.1 h.2.1).1, h.2.2⟩
      | lk s z t => exact fun h => ⟨h.1, h.2.1.1, h.2.2⟩
    refine ⟨Cs0 ++ Cs, ⟨?_, ?_⟩, by simp only [List.length_append]; omega, ?_⟩
    · intro C hC
      exact (List.mem_append.1 hC).elim (S0.1 C) (hS.1 C)
    · rw [List.flatten_append, List.flatMap_append, List.nodup_append]
      refine ⟨S0.2, hS.2, ?_⟩
      rintro m h1 n h2 rfl
      obtain ⟨e, he, me⟩ := List.mem_flatMap.1 h1
      obtain ⟨f, hf, mf⟩ := List.mem_flatMap.1 h2
      have := (mem_del.1 (h.act (del_ok o D) hf).1).2
      rw [← (mem_vm.1 mf).1, (mem_vm.1 me).1] at this
      exact this (in0 e he)
    · have := sum_remove_list X.len D o.nd dn ds
      have e : base (del X D) + (D.map X.len).sum = base X := by
        simpa [base, del] using this
      have : cost (Cs0 ++ Cs) = cost Cs0 + cost Cs := by simp [cost, List.sum_append_nat]
      omega

theorem Ind.nc {X : St V} (o : OK X) {I} (h : Ind X I) {a b} (ha : a ∈ I) (hb : b ∈ I) (n : a ≠ b) :
    ¬ Cf X a b := by
  have pw := h.2.2
  clear h
  induction I with
  | nil => cases ha
  | cons c I ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact (n (h1.trans h2.symm)).elim
    · subst h1; exact p1 _ h2
    · subst h2; exact fun c => p1 _ h1 (c.symm o)
    · exact ih h1 h2 p2

theorem Sol.pw {X : St V} {Cs} (S : Sol X Cs) :
    Cs.flatten.Pairwise fun a b => ∀ m ∈ vm a, m ∉ vm b := (nodup_flatMap.1 S.2).2

open Classical in
theorem sum_le_one {α : Type _} {P : α → Prop} {l : List α} (h : l.Pairwise fun a b => ¬ (P a ∧ P b)) :
    (l.map fun a => if P a then 1 else 0).sum ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 h
    rcases Classical.em (P a) with ha | ha
    · have : ∀ m : List α, (∀ b ∈ m, ¬ P b) → (m.map fun a => if P a then 1 else 0).sum = 0 := by
        intro m hm
        induction m with
        | nil => rfl
        | cons b m ih => simp [hm b (by simp), ih fun c hc => hm c (by simp [hc])]
      simp [ha, this l fun b hb hP => p1 b hb ⟨ha, hP⟩]
    · have := ih p2; simpa [ha] using this

end Tuza
