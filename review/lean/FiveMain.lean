/-
Theorem 1 of Five.tex, positive part, and Corollary 1. Lemma 2 (the cycle criterion) is the
construction of `P` from the cycles given by `transfer`.
-/
import Pentagon
import Root
namespace Tuza.Host
open Tuza Root
variable {n : Nat} {G : Graph n} {F : List (Tri n)} {S : List (Edge n)}

/-- Two triangles share a host edge. -/
def Share (t t' : Tri n) : Prop := ∃ e, e ∈ edges t ∧ e ∈ edges t'

/-! ### Names of steps -/

/-- The host edge named by a step leaving `t`. -/
def Nm (F : List (Tri n)) (S : List (Edge n)) (w : Wt (Tri n)) (t : Tri n) (e : Edge n) : Prop :=
  match w with
  | .col c => S[c.val]? = some e
  | .lk s _ _ => (ord F S t)[idx s]? = some e

theorem name {w x p y q} (h : Stp (sys F S) w x p y q) :
    ∃ e, Nm F S w x e ∧ e ∈ edges x ∧ e ∈ edges y ∧
      (∀ s h r, w = .lk s h r → (ord F S y)[idx r]? = some e) := by
  cases w with
  | col c =>
    obtain ⟨_, _, a, b⟩ := h
    obtain ⟨_, e, m, i⟩ := at_iff.1 a
    obtain ⟨_, e', m', i'⟩ := at_iff.1 b
    rw [m] at m'; cases m'
    exact ⟨e, m, i, i', by simp⟩
  | lk s h' r =>
    obtain ⟨rfl, ⟨_, _, _, e, a, b⟩, _⟩ := h
    exact ⟨e, a, (ord_mem a).1, (ord_mem b).1, by rintro _ _ _ ⟨⟩; exact b⟩

/-- Consecutive steps of a cycle are named by different host edges. -/
theorem name_ne (H : Hyp G F S) (sn : S.Nodup) {a b c : Arc (Tri n)} (h : Rel (sys F S) a b)
    (h' : Rel (sys F S) b c) {e f : Edge n} (he : Nm F S a.w a.g e)
    (he' : ∀ s h r, a.w = .lk s h r → (ord F S b.g)[idx r]? = some e) (hf : Nm F S b.w b.g f) : e ≠ f := by
  rintro rfl
  apply h.2
  have hb := (h'.1.src (sys_ok H sn)).1
  cases ha : a.w with
  | col k =>
    rw [ha] at he
    cases hw : b.w with
    | col k' =>
      rw [hw] at hf
      have : k = k' := Fin.ext (nodup_idx sn he hf)
      subst this; exact .inl ⟨k, rfl, rfl⟩
    | lk s h r =>
      rw [hw] at hf
      exact ((ord_mem hf).2.1 (List.mem_of_getElem? he)).elim
  | lk s h r =>
    have x := he' _ _ _ ha
    cases hw : b.w with
    | col k' =>
      rw [hw] at hf
      exact ((ord_mem x).2.1 (List.mem_of_getElem? hf)).elim
    | lk s' h' r' =>
      rw [hw] at hf
      have := idx_inj (nodup_idx ((edges_nodup (H.tri _ hb)).sublist List.filter_sublist) x hf)
      subst this
      exact .inr ⟨_, _, _, _, _, rfl, rfl⟩

/-- Section 2: a cycle whose consecutive names differ has length at least seven. -/
theorem seven (H : Hyp G F S) (sn : S.Nodup) {C : List (Arc (Tri n))} (h : Cyc (sys F S) C)
    (nd : (C.map (·.g)).Nodup) : 7 ≤ C.length := by
  have ok := sys_ok H sn
  have T : ∀ {a b : Arc (Tri n)}, Rel (sys F S) a b → IsTri G a.g := fun r => H.tri _ (r.1.src ok).1
  obtain ⟨l3, lo, run⟩ := h
  match C, l3, lo, run, nd with
  | [a, b, c], _, _, run, nd =>
    obtain ⟨r1, r2, r3, _⟩ := run a
    simp only [lst] at r1
    obtain ⟨e1, x1, p1, q1, y1⟩ := name r1.1
    obtain ⟨e2, x2, p2, q2, y2⟩ := name r2.1
    obtain ⟨e3, x3, p3, q3, y3⟩ := name r3.1
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    exact (host3 H.k4 (T r3) (T r1) (T r2) (name_ne H sn r2 r3 x2 y2 x3) (name_ne H sn r3 r1 x3 y3 x1)
      (name_ne H sn r1 r2 x1 y1 x2).symm q2 p3 q3 p1 p2 q1 nd.2.1).elim
  | [a, b, c, d, e], _, _, run, nd =>
    obtain ⟨r1, r2, r3, r4, r5, _⟩ := run a
    simp only [lst] at r1
    obtain ⟨e0, x0, p0, q0, y0⟩ := name r1.1
    obtain ⟨e1, x1, p1, q1, y1⟩ := name r2.1
    obtain ⟨e2, x2, p2, q2, y2⟩ := name r3.1
    obtain ⟨e3, x3, p3, q3, y3⟩ := name r4.1
    obtain ⟨e4, x4, p4, q4, y4⟩ := name r5.1
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, _⟩ := nd
    exact (no_pentagon H.k4 H.w5 (T r2) (T r3) (T r4) (T r5) (T r1) a1 a2 a3 a4 b1 b2 b3 c1 c2 d1
      q0 q1 q2 q3 q4 p1 p2 p3 p4 p0 (name_ne H sn r1 r2 x0 y0 x1) (name_ne H sn r2 r3 x1 y1 x2)
      (name_ne H sn r3 r4 x2 y2 x3) (name_ne H sn r4 r5 x3 y3 x4) (name_ne H sn r5 r1 x4 y4 x0)).elim
  | [], l, _, _, _ => simp at l
  | [_], l, _, _, _ => simp at l
  | [_, _], l, _, _, _ => simp at l
  | [_, _, _, _], _, l, _, _ => simp at l
  | [_, _, _, _, _, _], _, l, _, _ => simp at l
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _, _, _, _ => simp only [List.length_cons]; omega

/-! ### Labels of a cycle -/

theorem run_map {α β : Type _} {R : α → α → Prop} {R' : β → β → Prop} (f : α → β)
    (h : ∀ a b, R a b → R' (f a) (f b)) {l : List α} : ∀ {a}, Run R a l → Run R' (f a) (l.map f) := by
  induction l with
  | nil => intros; trivial
  | cons b l ih => intro a r; exact ⟨h _ _ r.1, ih r.2⟩

theorem lst_map {α β : Type _} (f : α → β) (l : List α) : ∀ d, lst (f d) (l.map f) = f (lst d l) := by
  induction l with
  | nil => intro d; rfl
  | cons a l ih => intro d; exact ih a

theorem lst_mem {α : Type _} {l : List α} (h : l ≠ []) (d : α) : lst d l ∈ l := by
  induction l generalizing d with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => simp [lst]
    | cons b l => exact List.mem_cons_of_mem _ (ih (by simp) a)

/-- A cyclic list of different labels, neighbours sharing a host edge. -/
def Ring (c : List (Tri n)) : Prop := c.Nodup ∧ ∀ d, Run (fun t t' => t ≠ t' ∧ Share t t') (lst d c) c

theorem run_ne {α : Type _} {R : α → α → Prop} {l : List α} : ∀ {a}, (a :: l).Nodup → Run R a l →
    Run (fun x y => x ≠ y ∧ R x y) a l := by
  induction l with
  | nil => intros; trivial
  | cons b l ih =>
    intro a nd r
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    exact ⟨⟨fun e => n1 (by simp [e]), r.1⟩, ih n2 r.2⟩

theorem ring_of_cyc {C : List (Arc (Tri n))} (h : Cyc (sys F S) C) (nd : (C.map (·.g)).Nodup) :
    Ring (C.map (·.g)) := by
  refine ⟨nd, fun d => ?_⟩
  obtain ⟨l3, _, run⟩ := h
  match C, l3 with
  | a :: b :: l, _ =>
    have r := run_map (R' := Share) (·.g) (fun x y r => by
      obtain ⟨e, _, p, q, _⟩ := name r.1; exact ⟨e, p, q⟩) (run a)
    have r : Run Share (lst a.g ((a :: b :: l).map fun x => x.g)) ((a :: b :: l).map fun x => x.g) := by
      rw [lst_map (fun x : Arc (Tri n) => x.g)]; exact r
    rw [lst_ne d a.g (by simp)]
    simp only [List.map_cons] at nd r ⊢
    refine ⟨⟨?_, r.1⟩, run_ne nd r.2⟩
    intro e
    have := lst_mem (l := b.g :: l.map (·.g)) (by simp) a.g
    rw [show lst a.g (a.g :: b.g :: l.map (·.g)) = lst a.g (b.g :: l.map (·.g)) from rfl] at e
    rw [e] at this
    exact (List.nodup_cons.1 nd).1 this

theorem run_get {α : Type _} {R : α → α → Prop} {l : List α} : ∀ {a}, Run R a l →
    ∀ j (h : j < l.length), R ((a :: l)[j]'(by simp only [List.length_cons]; omega)) l[j] := by
  induction l with
  | nil => intro a _ j h; simp at h
  | cons b l ih =>
    intro a r j h
    cases j with
    | zero => exact r.1
    | succ j => exact ih r.2 j (by simpa using h)

theorem lst_get {α : Type _} {l : List α} (h : 0 < l.length) (d : α) : lst d l = l[l.length - 1]'(by omega) := by
  induction l generalizing d with
  | nil => simp at h
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => rw [show lst d (a :: b :: l) = lst a (b :: l) from rfl, ih (by simp)]; simp

theorem Ring.share {c : List (Tri n)} (h : Ring c) {i j : Nat} (hi : i < c.length) (hj : j < c.length)
    (e : j = (i + 1) % c.length) : Share c[i] c[j] := by
  have r := run_get (h.2 c[i]) j hj
  rcases next_eq hi with ⟨a, b⟩ | ⟨a, b⟩
  · have : j = i + 1 := e.trans a
    subst this; exact r.2
  · have : j = 0 := e.trans a
    subst this
    have r := r.2
    simp only [List.getElem_cons_zero] at r
    rw [lst_get (by omega)] at r
    have : c.length - 1 = i := by omega
    simpa only [this] using r

theorem Share.symm {t t' : Tri n} (h : Share t t') : Share t' t := h.imp fun _ h => ⟨h.2, h.1⟩

theorem count_run {α : Type _} {R : α → α → Prop} {p : α → Bool} (h : ∀ x y, R x y → p x = true → p y = true → False)
    {l : List α} : ∀ {a}, Run R a l →
      2 * l.countP p + (if p a then 1 else 0) ≤ l.length + (if p (lst a l) then 1 else 0) := by
  induction l with
  | nil => intro a _; simp [lst]
  | cons b l ih =>
    intro a r
    have h1 := ih r.2
    have h2 := h a b r.1
    simp only [List.countP_cons, List.length_cons, lst]
    cases ha : p a <;> cases hb : p b <;> simp only [ha, hb, if_true, Bool.false_eq_true, if_false] at h1 h2 ⊢ <;>
      first | omega | exact (h2 trivial trivial).elim

theorem Packing.sep {J} (hJ : Packing F J) {x y : Tri n} (hx : x ∈ J) (hy : y ∈ J) (ne : x ≠ y) :
    ¬ Share x y := by
  rintro ⟨e, m, m'⟩
  have pw := hJ.2.2
  clear hJ
  induction J with
  | nil => cases hx
  | cons z J ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
    rcases List.mem_cons.1 hx with h1 | h1 <;> rcases List.mem_cons.1 hy with h2 | h2
    · exact ne (h1.trans h2.symm)
    · subst h1; exact p1 _ h2 e m m'
    · subst h2; exact p1 _ h1 e m' m
    · exact ih h1 h2 p2

/-- A packing contains at most half of a cycle's labels. -/
theorem Ring.half {c : List (Tri n)} (h : Ring c) {J} (hJ : Packing F J) [DecidablePred (· ∈ J)] :
    c.countP (fun t => t ∈ J) ≤ c.length / 2 := by
  cases c with
  | nil => simp
  | cons t c =>
    have := count_run (p := fun t => decide (t ∈ J)) (fun x y ⟨ne, sh⟩ hx hy =>
      hJ.sep (by simpa using hx) (by simpa using hy) ne sh) (h.2 t)
    rw [show lst (lst t (t :: c)) (t :: c) = lst t (t :: c) from rfl] at this
    omega

/-! ### From a list of components to a labelled graph -/

theorem comp_of {L : List (List (Tri n))} {e} (h : IsE (L.map (·.length)) e) :
    ∃ hi : e.1 < L.length, e.2 < L[e.1].length := by
  obtain ⟨k, h, l⟩ := h
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.1 h
  have hi' : e.1 < L.length := by simpa using hi
  exact ⟨hi', by rw [List.getElem_map] at eq; rw [eq]; exact l⟩

/-- The label of an edge of `P`, for the components `L`. -/
def lab (L : List (List (Tri n))) (e : {e // IsE (L.map (·.length)) e}) : Tri n :=
  (L[e.1.1]'(comp_of e.2).1)[e.1.2]'(comp_of e.2).2

theorem lab_spec {L : List (List (Tri n))} (e : {e // IsE (L.map (·.length)) e}) :
    ∃ c, ∃ hi : e.1.1 < L.length, ∃ hj : e.1.2 < c.length, c = L[e.1.1] ∧ lab L e = c[e.1.2] ∧
      (L.map (·.length)).getD e.1.1 0 = c.length := by
  obtain ⟨hi, hj⟩ := comp_of e.2
  exact ⟨_, hi, hj, rfl, rfl, by simp [List.getD, List.getElem?_eq_getElem hi]⟩

theorem lab_mem {L : List (List (Tri n))} (e) : lab L e ∈ L.flatten := by
  obtain ⟨c, hi, hj, rfl, h, _⟩ := lab_spec e
  rw [h]; exact List.mem_flatten.2 ⟨_, List.getElem_mem hi, List.getElem_mem hj⟩

theorem lab_inj {L : List (List (Tri n))} (nd : L.flatten.Nodup) {e f} (h : lab L e = lab L f) : e = f := by
  obtain ⟨c, hi, hj, rfl, h1, _⟩ := lab_spec e
  obtain ⟨c', hi', hj', rfl, h2, _⟩ := lab_spec f
  obtain ⟨n1, n2⟩ := List.pairwise_flatten.1 nd
  have n2 := List.pairwise_iff_getElem.1 n2
  rw [h1, h2] at h
  have : e.1.1 = f.1.1 := by
    rcases Nat.lt_trichotomy e.1.1 f.1.1 with l | l | l
    · exact (n2 _ _ hi hi' l _ (List.getElem_mem hj) _ (List.getElem_mem hj') h).elim
    · exact l
    · exact (n2 _ _ hi' hi l _ (List.getElem_mem hj') _ (List.getElem_mem hj) h.symm).elim
  obtain ⟨⟨i, j⟩, he⟩ := e
  obtain ⟨⟨i', j'⟩, hf⟩ := f
  simp only at this h hj hj'
  subst this
  have := nodup_idx (n1 _ (List.getElem_mem hi)) (List.getElem?_eq_getElem hj) (by rw [List.getElem?_eq_getElem hj', h])
  subst this; rfl

theorem lab_share {L : List (List (Tri n))} (hL : ∀ c ∈ L, c.length = 1 ∨ (3 ≤ c.length ∧ Ring c)) {e f}
    (ne : e ≠ f) (m : Meet (L.map (·.length)) e.1 f.1) : Share (lab L e) (lab L f) := by
  obtain ⟨c, hi, hj, rfl, h1, k1⟩ := lab_spec e
  obtain ⟨c', hi', hj', rfl, h2, k2⟩ := lab_spec f
  have ii : e.1.1 = f.1.1 := by
    rcases m with h | h | h | h
    · exact (Prod.ext_iff.1 h).1
    · exact (Prod.ext_iff.1 h).1
    · exact (Prod.ext_iff.1 h).1
    · exact (Prod.ext_iff.1 h).1
  rw [h1, h2]
  obtain ⟨⟨i, j⟩, he⟩ := e
  obtain ⟨⟨i', j'⟩, hf⟩ := f
  simp only at ii hj hj' k1 ⊢
  subst ii
  have jj : j ≠ j' := by rintro rfl; exact ne rfl
  have hj2 : j' < L[i].length := hj'
  have hj1 : j < L[i].length := hj
  rcases hL _ (List.getElem_mem hi) with l | ⟨l, R⟩
  · have l' : L[i].length = 1 := l
    omega
  · simp only [Meet, Root.fst, snd, k1, if_neg (show L[i].length ≠ 1 by omega), Prod.mk.injEq, true_and] at m
    rcases m with m | m | m | m
    · exact (jj m).elim
    · exact (R.share hj' hj m).symm
    · exact R.share hj hj' m.symm
    · have := next_eq hj; have := next_eq hj'; omega

/-! ### The theorem -/

theorem filter_split {α : Type _} (p : α → Bool) (l : List α) :
    l.length = (l.filter p).length + (l.filter fun a => !p a).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih] <;> omega

theorem weak_duality {I Q} (hI : Packing F I) (hQ : Cover G F Q) : I.length ≤ Q.length := by
  obtain ⟨hn, hF, pw⟩ := hI
  have : ∀ I : List (Tri n), (∀ t ∈ I, t ∈ F) → I.Pairwise (fun t t' => ∀ e ∈ edges t, e ∉ edges t') →
      ∃ E : List (Edge n), E.length = I.length ∧ E.Nodup ∧ ∀ e ∈ E, e ∈ Q ∧ ∃ t ∈ I, e ∈ edges t := by
    intro I
    induction I with
    | nil => intro _ _; exact ⟨[], rfl, by simp, by simp⟩
    | cons t I ih =>
      intro hF pw
      obtain ⟨p1, p2⟩ := List.pairwise_cons.1 pw
      obtain ⟨E, l, nd, h⟩ := ih (fun u hu => hF u (by simp [hu])) p2
      obtain ⟨e, he, m⟩ := hQ.2 t (hF t (by simp))
      refine ⟨e :: E, by simp [l], List.nodup_cons.2 ⟨fun hE => ?_, nd⟩, ?_⟩
      · obtain ⟨_, u, hu, m'⟩ := h e hE; exact p1 u hu e m m'
      · intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact ⟨he, t, by simp, m⟩
        · obtain ⟨a, u, hu, m'⟩ := h f hf; exact ⟨a, u, by simp [hu], m'⟩
  obtain ⟨E, l, nd, h⟩ := this I hF pw
  rw [← l]; exact nodup_len nd fun e he => (h e he).1

/-- Repetitions in the list of exceptional edges can be dropped. -/
theorem Hyp.dedup (H : Hyp G F S) : ∃ S', S'.Nodup ∧ Hyp G F S' := by
  classical
  have : ∀ S : List (Edge n), ∃ S' : List (Edge n), S'.Nodup ∧ S'.length ≤ S.length ∧ ∀ e, e ∈ S' ↔ e ∈ S := by
    intro S
    induction S with
    | nil => exact ⟨[], by simp, by simp, by simp⟩
    | cons a S ih =>
      obtain ⟨S', nd, l, h⟩ := ih
      rcases Classical.em (a ∈ S) with ha | ha
      · refine ⟨S', nd, by simp only [List.length_cons]; omega, fun e => ?_⟩
        rw [h, List.mem_cons]
        exact ⟨.inr, fun h => h.elim (· ▸ ha) id⟩
      · exact ⟨a :: S', List.nodup_cons.2 ⟨by rwa [h], nd⟩, by simp only [List.length_cons]; omega, by simp [h]⟩
  obtain ⟨S', nd, l, h⟩ := this S
  refine ⟨S', nd, ⟨H.k4, H.w5, H.nd, H.tri, Nat.le_trans l H.five, fun e he => H.two e (by rwa [← h]), ?_⟩⟩
  intro t ht
  have := H.most t ht
  simpa only [ord, h] using this

/-- The conclusion of Theorem 1: a disjoint union `P K` of isolated edges and odd cycles of length at
least seven, with matching number `ν` and vertex-cover number `τ`, whose edges carry different
selected triangles so that meeting edges have labels sharing a host edge, and `|E(P)| ≤ |F|`. -/
def Transfer (F : List (Tri n)) (ν τ : Nat) : Prop :=
  ∃ (K : List Nat) (label : {e // IsE K e} → Tri n),
    (∀ k ∈ K, k = 1 ∨ (7 ≤ k ∧ k % 2 = 1)) ∧
    IsMax (Matching K) ν ∧ IsMin (VCover K) τ ∧
    (∀ e, label e ∈ F) ∧ (∀ e f, label e = label f → e = f) ∧
    (∀ e f, e ≠ f → Meet K e.1 f.1 → Share (label e) (label f)) ∧
    ∀ E : List {e // IsE K e}, E.Nodup → E.length ≤ F.length

/-- **Theorem 1 (five exceptional edges), positive part.** Let `G` be a finite simple graph without
`K₄` and `W₅`, `F` a family of different triangles of `G`, and `S` at most five edges such that every
other edge lies in at most two members of `F` and every member of `F` has at most two edges outside `S`
of multiplicity two. Then the packing and cover numbers `ν, τ` of `F` transfer. -/
theorem five_exceptional_edges (H : Hyp G F S) {ν τ : Nat} (hν : IsMax (Packing F) ν)
    (hτ : IsMin (Cover G F) τ) : Transfer F ν τ := by
  classical
  obtain ⟨S, sn, H⟩ := H.dedup
  have ok := sys_ok H sn
  obtain ⟨⟨J, hJ, lJ⟩, hν⟩ := hν
  obtain ⟨⟨Q0, hQ0, lQ⟩, hτ⟩ := hτ
  have wd : ν ≤ τ := by rw [← lJ, ← lQ]; exact weak_duality hJ hQ0
  obtain ⟨Cs, hS, hb, hc⟩ := transfer ok ν τ (fun I hI => hν I (ind_packing H hI)) (fun Q hQ => by
    obtain ⟨Q', hQ', l⟩ := cvr_cover H hQ
    exact Nat.le_trans (hτ Q' hQ') l)
  have b0 : base (sys F S) = 0 := by
    have : ∀ l : List (Tri n), (l.map (sys F S).len).sum = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => rw [List.map_cons, List.sum_cons, ih]; rfl
    exact this _
  -- the first `τ - ν` cycles
  let R := Cs.take (τ - ν)
  have Rl : R.length = τ - ν := by simp only [R, List.length_take]; omega
  have RC : ∀ C ∈ R, C ∈ Cs := fun C hC => List.mem_of_mem_take hC
  have gnd : (Cs.flatten.map (·.g)).Nodup := by
    refine List.pairwise_map.2 (hS.pw.imp_of_mem ?_)
    intro a b ha hb dj e
    have pa := (hS.act ok ha).2.1
    have pb := (hS.act ok hb).2.1
    have ha0 : a.p = 0 := Nat.le_zero.1 pa
    have hb0 : b.p = 0 := Nat.le_zero.1 pb
    refine dj _ (p_mem a) ?_
    rw [e, ha0, ← hb0]; exact p_mem b
  have sub : R.flatten.Sublist Cs.flatten := by
    have : R.flatten ++ (Cs.drop (τ - ν)).flatten = Cs.flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [← this]; exact List.sublist_append_left _ _
  let FL := R.flatten.map (·.g)
  have FLnd : FL.Nodup := gnd.sublist (sub.map _)
  have FLF : ∀ t ∈ FL, t ∈ F := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
    exact (hS.act ok (sub.subset ha)).1
  let s := (R.map fun C => C.length / 2).sum
  have sν : s ≤ ν := by
    have h1 : s ≤ (Cs.map fun C => C.length / 2).sum := by
      have : (R.map fun C => C.length / 2).sum + ((Cs.drop (τ - ν)).map fun C => C.length / 2).sum =
          (Cs.map fun C => C.length / 2).sum := by
        rw [← List.sum_append_nat, ← List.map_append, List.take_append_drop]
      omega
    rw [cost_eq] at hc; omega
  have each : ∀ C ∈ R, (C.map (·.g)).Nodup := by
    intro C hC
    have : C.Sublist Cs.flatten := List.sublist_flatten_of_mem (RC C hC)
    exact gnd.sublist (this.map _)
  have ring : ∀ C ∈ R, Ring (C.map (·.g)) := fun C hC => ring_of_cyc (hS.1 C (RC C hC)) (each C hC)
  -- at most `s` members of the packing lie on the cycles
  have inJ : (J.filter fun t => t ∈ FL).length ≤ s := by
    have h1 : (J.filter fun t => t ∈ FL).length ≤ (FL.filter fun t => t ∈ J).length := by
      refine nodup_len (hJ.1.sublist List.filter_sublist) fun t ht => ?_
      simp only [List.mem_filter, decide_eq_true_eq] at ht ⊢; exact ⟨ht.2, ht.1⟩
    refine Nat.le_trans h1 ?_
    rw [← List.countP_eq_length_filter]
    have : ∀ R' : List (List (Arc (Tri n))), (∀ C ∈ R', C ∈ R) →
        (R'.flatten.map (·.g)).countP (fun t => t ∈ J) ≤ (R'.map fun C => C.length / 2).sum := by
      intro R' hR
      induction R' with
      | nil => simp
      | cons C R' ih =>
        have h1 := (ring C (hR C (by simp))).half hJ
        have h2 := ih fun D hD => hR D (by simp [hD])
        rw [List.length_map] at h1
        simp only [List.flatten_cons, List.map_append, List.countP_append, List.map_cons, List.sum_cons]
        omega
    exact this R fun _ h => h
  let iso := (J.filter fun t => ¬ t ∈ FL).take (ν - s)
  have isol : iso.length = ν - s := by
    have := filter_split (fun t => decide (t ∈ FL)) J
    have e : (J.filter fun t => ¬ t ∈ FL) = J.filter fun t => !decide (t ∈ FL) := by
      refine List.filter_congr fun a _ => by simp
    simp only [iso, List.length_take, e]; omega
  have isoJ : ∀ t ∈ iso, t ∈ J ∧ t ∉ FL := by
    intro t ht
    have := List.mem_filter.1 (List.mem_of_mem_take ht)
    exact ⟨this.1, by simpa using this.2⟩
  let L : List (List (Tri n)) := R.map (·.map (·.g)) ++ iso.map fun t => [t]
  have Lf : L.flatten = FL ++ iso := by
    have : ∀ l : List (Tri n), (l.map fun t => [t]).flatten = l := by
      intro l; induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    simp only [L, List.flatten_append, this, FL, List.map_flatten]
  have Lnd : L.flatten.Nodup := by
    rw [Lf]
    refine List.nodup_append.2 ⟨FLnd, (hJ.1.sublist List.filter_sublist).sublist (List.take_sublist _ _), ?_⟩
    rintro a ha b hb rfl; exact (isoJ a hb).2 ha
  have LF : ∀ t ∈ L.flatten, t ∈ F := by
    rw [Lf]; intro t ht
    exact (List.mem_append.1 ht).elim (FLF t) (fun h => hJ.2.1 t (isoJ t h).1)
  have comp : ∀ c ∈ L, c.length = 1 ∨ (7 ≤ c.length ∧ c.length % 2 = 1 ∧ Ring c) := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hc
      right
      have cy := hS.1 C (RC C hC)
      exact ⟨by rw [List.length_map]; exact seven H sn cy (each C hC), by rw [List.length_map]; exact cy.2.1, ring C hC⟩
    · obtain ⟨t, _, rfl⟩ := List.mem_map.1 hc; exact .inl rfl
  have K7 : ∀ k ∈ L.map (·.length), k = 1 ∨ (7 ≤ k ∧ k % 2 = 1) := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
    exact (comp c hc).imp id fun h => ⟨h.1, h.2.1⟩
  have good : Good (L.map (·.length)) := fun k hk => (K7 k hk).imp id fun h => ⟨by omega, h.2⟩
  have ones : ∀ (f : Nat → Nat), f 1 = 1 → ∀ l : List (Tri n), (((l.map fun t => [t]).map (·.length)).map f).sum = l.length := by
    intro f h l; induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, List.length_nil, h]; omega
  have summ : ((L.map (·.length)).map mv).sum = ν := by
    have : ∀ R' : List (List (Arc (Tri n))), (∀ C ∈ R', C ∈ R) →
        (((R'.map (·.map (·.g))).map (·.length)).map mv).sum = (R'.map fun C => C.length / 2).sum := by
      intro R' hR
      induction R' with
      | nil => rfl
      | cons C R' ih =>
        have := (hS.1 C (RC C (hR C (by simp)))).1
        have ih := ih fun D hD => hR D (by simp [hD])
        simp only [List.map_cons, List.sum_cons, List.length_map, mv, if_neg (show C.length ≠ 1 by omega)] at ih ⊢
        omega
    simp only [L, List.map_append, List.sum_append_nat, ones mv rfl, isol]
    have := this R fun _ h => h
    omega
  have sumc : ((L.map (·.length)).map cv).sum = τ := by
    have : ∀ R' : List (List (Arc (Tri n))), (∀ C ∈ R', C ∈ R) →
        (((R'.map (·.map (·.g))).map (·.length)).map cv).sum = (R'.map fun C => C.length / 2).sum + R'.length := by
      intro R' hR
      induction R' with
      | nil => rfl
      | cons C R' ih =>
        have := (hS.1 C (RC C (hR C (by simp)))).2.1
        have ih := ih fun D hD => hR D (by simp [hD])
        simp only [List.map_cons, List.sum_cons, List.length_map, cv, List.length_cons] at ih ⊢
        omega
    simp only [L, List.map_append, List.sum_append_nat, ones cv rfl, isol]
    have := this R fun _ h => h
    omega
  refine ⟨L.map (·.length), lab L, K7, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun e => LF _ (lab_mem e), fun e f => lab_inj Lnd, ?_, ?_⟩
  · obtain ⟨M, h, l⟩ := matching_ex good; exact ⟨M, h, l.trans summ⟩
  · intro M h; rw [← summ]; exact matching_le good h
  · obtain ⟨M, h, l⟩ := cover_ex good; exact ⟨M, h, l.trans sumc⟩
  · intro M h; rw [← sumc]; exact cover_ge good h
  · intro e f ne m
    exact lab_share (fun c hc => (comp c hc).imp id fun h => ⟨by omega, h.2.2⟩) ne m
  · intro E nd
    have := nodup_len (l := E.map (lab L)) (m := F) (List.pairwise_map.2 (nd.imp fun n e => n (lab_inj Lnd e)))
      (by intro t ht; obtain ⟨e, _, rfl⟩ := List.mem_map.1 ht; exact LF _ (lab_mem e))
    simpa using this

/-! ### The two optima exist, and Corollary 1 -/

theorem max_exists {α : Type _} {P : List α → Prop} (B : Nat) (h0 : P []) (h : ∀ l, P l → l.length ≤ B) :
    ∃ k, IsMax P k := by
  have : ∀ m, (∀ l, P l → l.length ≤ m) → ∃ k, IsMax P k := by
    intro m
    induction m with
    | zero => intro h; exact ⟨0, ⟨[], h0, rfl⟩, h⟩
    | succ m ih =>
      intro h
      rcases Classical.em (∃ l, P l ∧ l.length = m + 1) with e | e
      · exact ⟨m + 1, e, h⟩
      · exact ih fun l hl => by
          have := h l hl
          have : l.length ≠ m + 1 := fun k => e ⟨l, hl, k⟩
          omega
  exact this B h

theorem min_exists {α : Type _} {P : List α → Prop} {l0 : List α} (h0 : P l0) : ∃ k, IsMin P k := by
  have : ∀ m, (∃ l, P l ∧ l.length ≤ m) → ∃ k, IsMin P k := by
    intro m
    induction m with
    | zero => rintro ⟨l, h, e⟩; exact ⟨0, ⟨l, h, Nat.le_zero.1 e⟩, fun _ _ => Nat.zero_le _⟩
    | succ m ih =>
      rintro ⟨l, h, e⟩
      rcases Classical.em (∃ l, P l ∧ l.length ≤ m) with e' | e'
      · exact ih e'
      · have low : ∀ l, P l → m + 1 ≤ l.length := fun l hl => by
          have : ¬ l.length ≤ m := fun k => e' ⟨l, hl, k⟩
          omega
        exact ⟨m + 1, ⟨l, h, Nat.le_antisymm e (low l h)⟩, low⟩
  exact this _ ⟨l0, h0, Nat.le_refl _⟩

theorem nu_exists (F : List (Tri n)) : ∃ ν, IsMax (Packing F) ν :=
  max_exists F.length ⟨by simp, by simp, .nil⟩ fun _ h => nodup_len h.1 h.2.1

theorem tau_exists (h : ∀ t ∈ F, IsTri G t) : ∃ τ, IsMin (Cover G F) τ :=
  min_exists (l0 := F.map fun t => (t.1, t.2.1)) ⟨by
    intro e he; obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
    exact edge_of_tri (h t ht) (by simp [edges]), fun t ht => ⟨_, List.mem_map_of_mem ht, by simp [edges]⟩⟩

theorem ratio_sum {K : List Nat} (h7 : ∀ k ∈ K, k = 1 ∨ (7 ≤ k ∧ k % 2 = 1)) :
    3 * (K.map cv).sum ≤ 4 * (K.map mv).sum := by
  induction K with
  | nil => simp
  | cons k K ih =>
    have := ih fun k hk => h7 k (by simp [hk])
    have : 3 * cv k ≤ 4 * mv k := by
      rcases h7 k (by simp) with rfl | h
      · decide
      · simp only [cv, mv, if_neg (show k ≠ 1 by omega)]; omega
    simp only [List.map_cons, List.sum_cons]; omega

theorem Transfer.ratio {ν τ : Nat} (h : Transfer F ν τ) : 3 * τ ≤ 4 * ν := by
  obtain ⟨K, _, h7, ⟨_, hM⟩, ⟨_, hQ⟩, _⟩ := h
  have good : Good K := fun k hk => (h7 k hk).imp id fun h => ⟨by omega, h.2⟩
  obtain ⟨M, a, b⟩ := matching_ex good
  obtain ⟨Q, c, d⟩ := cover_ex good
  have h1 := hM M a; have h2 := hQ Q c
  have := ratio_sum h7
  omega

theorem Hyp.sub (H : Hyp G F S) {F' : List (Tri n)} (nd : F'.Nodup) (sub : ∀ t ∈ F', t ∈ F) : Hyp G F' S := by
  have le : ∀ e, mult F' e ≤ mult F e := by
    intro e
    rw [mult, mult, List.countP_eq_length_filter, List.countP_eq_length_filter]
    refine nodup_len (nd.sublist List.filter_sublist) fun t ht => ?_
    have := List.mem_filter.1 ht
    exact List.mem_filter.2 ⟨sub t this.1, this.2⟩
  refine ⟨H.k4, H.w5, nd, fun t ht => H.tri t (sub t ht), H.five, fun e he => Nat.le_trans (le e) (H.two e he), ?_⟩
  intro t ht
  refine Nat.le_trans (nodup_len ((edges_nodup (H.tri t (sub t ht))).sublist List.filter_sublist) fun e he => ?_)
    (H.most t (sub t ht))
  simp only [ord, List.mem_filter, decide_eq_true_eq] at he ⊢
  exact ⟨he.1, he.2.1, Nat.le_antisymm (H.two e he.2.1) (he.2.2 ▸ le e)⟩

/-- **Corollary 1.** `3τ ≤ 4ν`, for the family and for each of its subfamilies. -/
theorem ratio (H : Hyp G F S) {F' : List (Tri n)} (nd : F'.Nodup) (sub : ∀ t ∈ F', t ∈ F) {ν τ : Nat}
    (hν : IsMax (Packing F') ν) (hτ : IsMin (Cover G F') τ) : 3 * τ ≤ 4 * ν :=
  (five_exceptional_edges (H.sub nd sub) hν hτ).ratio

end Tuza.Host
#print axioms Tuza.Host.five_exceptional_edges
#print axioms Tuza.Host.ratio
