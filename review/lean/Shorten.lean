/-
Section 3 of Five.tex, part 2: extraction of an odd cycle through an unmarked label, and
shortening an odd interval by two unmarked labels.
-/
import Compress
namespace Tuza
universe u
variable {V : Type u}

theorem unmarked_nb {X : St V} {u g} (hu : Unmarked X u) (h : Cf X u g) :
    ∃ s r, X.lk u s g r := by
  rcases h with ⟨c, p, q, a, _⟩ | h
  · rw [hu.2] at a; cases a
  · exact h

theorem endp_zero {n : Nat} (h : n = 0) (s : Bool) : endp n s = 0 := by subst h; cases s <;> rfl

/-- `u` has all its neighbours among `x`: delete both, covered by one link. -/
theorem del_leaf {X : St V} (o : OK X) {u x a s} (hu : Unmarked X u) (L : X.lk u a x s)
    (h : ∀ g t r, X.lk u t g r → g = x) : Red X (del X [u, x]) 1 0 := by
  refine del_red o (u := u) (Q0 := [.lk u a x s]) (Cs0 := []) ?_ ?_ (by simp) ?_ ?_ ?_ ⟨by simp, by simp⟩
    (by simp) (by simp) (by simp [cost])
  · simp only [List.nodup_cons, List.mem_singleton]
    exact ⟨by rintro rfl; exact o.noself L, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact o.lk_act L
    · exact o.lk_act' L
  · intro g c; obtain ⟨t, r, l⟩ := unmarked_nb hu c; simp [h g t r l]
  · simpa using L
  · simp [Rs.Cov]

/-- `u` is isolated. -/
theorem del_isolate {X : St V} (o : OK X) {u} (ha : u ∈ X.act) (hu : Unmarked X u)
    (h : ∀ g t r, ¬ X.lk u t g r) : Red X (del X [u]) 1 0 := by
  refine del_red o (u := u) (Q0 := [.one u]) (Cs0 := []) (by simp) (by simpa using ha) (by simp) ?_
    (by simp [Rs.Valid]) (by simp [Rs.Cov]) ⟨by simp, by simp⟩ (by simp) (by simp) (by simp [cost])
  intro g c; obtain ⟨t, r, l⟩ := unmarked_nb hu c; exact (h g t r l).elim

/-- An invalid group: the two neighbours `x, y` of the unmarked label `u` conflict again. This
gives an odd cycle through `x, u, y`; the three groups are deleted. -/
theorem extract {X : St V} (o : OK X) {u x y a s r} (hu : Unmarked X u) (L : X.lk u a x s)
    (L' : X.lk u (!a) y r) (xy : x ≠ y) (c : Cf X x y) : Red X (del X [u, x, y]) 1 1 := by
  have ux : u ≠ x := by rintro rfl; exact o.noself L
  have uy : u ≠ y := by rintro rfl; exact o.noself L'
  have : ∃ w p q, Stp X w y q x p ∧ ¬ Bad (.lk (!a) y r) w ∧ ¬ Bad w (.lk s u a) := by
    rcases c with ⟨c, p, q, h, h'⟩ | ⟨t, t', h⟩
    · exact ⟨.col c, p, q, ⟨o.lk_act' L', o.lk_act' L, h', h⟩, by simp [Bad], by simp [Bad]⟩
    · refine ⟨.lk t' x t, _, _, ⟨rfl, o.symm h, rfl, rfl⟩, ?_, ?_⟩
      · rintro (⟨c, e, _⟩ | ⟨_, _, _, _, _, e, e'⟩)
        · cases e
        · cases e; cases e'; exact ux (o.one (o.symm L') (o.symm h)).1
      · rintro (⟨c, e, _⟩ | ⟨_, _, _, _, _, e, e'⟩)
        · cases e
        · cases e; cases e'; exact uy (o.one (o.symm L) h).1
  obtain ⟨w, p, q, st, b1, b2⟩ := this
  have hp := (st.tgt o).2
  have hq := (st.src o).2
  have hs := endp_le (X.len x) s
  have hr := endp_le (X.len y) r
  let e1 : Arc V := ⟨x, p, endp (X.len x) s, .lk s u a⟩
  let e2 : Arc V := ⟨u, 0, 0, .lk (!a) y r⟩
  let e3 : Arc V := ⟨y, endp (X.len y) r, q, w⟩
  have r1 : Rel X e1 e2 := ⟨⟨rfl, o.symm L, rfl, (endp_zero hu.1 _).symm⟩, by
    rintro (⟨c, e, _⟩ | ⟨_, _, _, _, _, e, e'⟩)
    · cases e
    · injection e with _ _ h; injection e' with h'; subst h; cases a <;> cases h'⟩
  have r2 : Rel X e2 e3 := ⟨⟨rfl, L', (endp_zero hu.1 _).symm, rfl⟩, b1⟩
  have r3 : Rel X e3 e1 := ⟨st, b2⟩
  refine del_red o (u := u) (Q0 := [.lk u a x s, .one y]) (Cs0 := [[e1, e2, e3]]) ?_ ?_ (by simp) ?_ ?_ ?_
    ⟨?_, ?_⟩ ?_ (by simp) ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨ux, uy⟩, xy, by simp⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl | rfl)
    · exact o.lk_act L
    · exact o.lk_act' L
    · exact o.lk_act' L'
  · intro g c; obtain ⟨t, r', l⟩ := unmarked_nb hu c
    have : t = a ∨ t = !a := by cases t <;> cases a <;> simp
    rcases this with rfl | rfl
    · simp [(o.one l L).1]
    · simp [(o.one l L').1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro g (rfl | rfl)
    · exact L
    · trivial
  · simp [Rs.Cov]
  · simp only [List.mem_singleton]; rintro C rfl
    exact ⟨by simp, by simp, fun d => ⟨r3, r1, r2, trivial⟩⟩
  · refine nodup_flatMap.2 ⟨fun a _ => vm_nodup a, ?_⟩
    have D : ∀ a b : Arc V, a.g ≠ b.g → ∀ m ∈ vm a, m ∉ vm b := fun a b n m h h' =>
      n ((mem_vm.1 h).1.symm.trans (mem_vm.1 h').1)
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    refine .cons ?_ (.cons ?_ (.cons (by simp) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl)
      · exact D _ _ ux.symm
      · exact D _ _ xy
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b rfl; exact D _ _ uy
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro e (rfl | rfl | rfl) <;> simp [e1, e2, e3]
  · simp only [cost, cst, gp, e1, e2, e3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    omega

/-! ### Shortening -/

/-- The new link `x – y` in place of `x – u – v – y`. -/
def Nl (x y : V) (s r : Bool) (g : V) (t : Bool) (h : V) (t' : Bool) : Prop :=
  (g = x ∧ t = s ∧ h = y ∧ t' = r) ∨ (g = y ∧ t = r ∧ h = x ∧ t' = s)

noncomputable def shorten (X : St V) (u v x y : V) (s r : Bool) : St V :=
  { del X [u, v] with lk := fun g t h t' => (del X [u, v]).lk g t h t' ∨ Nl x y s r g t h t' }

/-- The data of an interval `x – u – v – y` with `u, v` unmarked and `x ≠ y`. -/
structure Sh (X : St V) (u v x y : V) (s a b r : Bool) : Prop where
  o : OK X
  hu : Unmarked X u
  hv : Unmarked X v
  L1 : X.lk x s u a
  L2 : X.lk u (!a) v b
  L3 : X.lk v (!b) y r
  xy : x ≠ y
  xv : x ≠ v
  yu : y ≠ u

variable {X : St V} {u v x y : V} {s a b r : Bool}

theorem Sh.xu (H : Sh X u v x y s a b r) : x ≠ u := by rintro rfl; exact H.o.noself H.L1
theorem Sh.yv (H : Sh X u v x y s a b r) : y ≠ v := by rintro rfl; exact H.o.noself H.L3
theorem Sh.uv (H : Sh X u v x y s a b r) : u ≠ v := by rintro rfl; exact H.o.noself H.L2

theorem Sh.act (_ : Sh X u v x y s a b r) {g} : g ∈ (shorten X u v x y s r).act ↔ g ∈ X.act ∧ g ≠ u ∧ g ≠ v := by
  have := @mem_del V X [u, v] g
  simpa [shorten] using this

/-- An old link at the end used by the new one leads into the removed interval. -/
theorem Sh.old (H : Sh X u v x y s a b r) {g t h t'} (l : (del X [u, v]).lk g t h t') :
    ¬ (g = x ∧ t = s) ∧ ¬ (g = y ∧ t = r) := by
  obtain ⟨l, _, h2⟩ := l
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
  constructor
  · rintro ⟨rfl, rfl⟩; exact h2.1 (H.o.one l H.L1).1
  · rintro ⟨rfl, rfl⟩; exact h2.2 (H.o.one l (H.o.symm H.L3)).1

theorem Sh.nb (H : Sh X u v x y s a b r) {g t} :
    (∃ h t', (shorten X u v x y s r).lk g t h t') → ∃ h t', X.lk g t h t' := by
  rintro ⟨h, t', l | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩
  · exact ⟨_, _, l.1⟩
  · exact ⟨_, _, H.L1⟩
  · exact ⟨_, _, H.o.symm H.L3⟩

theorem Sh.ok (H : Sh X u v x y s a b r) : OK (shorten X u v x y s r) where
  nd := (del_ok H.o _).nd
  lk_act := by
    rintro g t h t' (l | ⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact (del_ok H.o _).lk_act l
    · exact H.act.2 ⟨H.o.lk_act H.L1, H.xu, H.xv⟩
    · exact H.act.2 ⟨H.o.lk_act' H.L3, H.yu, H.yv⟩
  pos_le := (del_ok H.o _).pos_le
  marked := (del_ok H.o _).marked
  symm := by
    rintro g t h t' (l | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · exact .inl ((del_ok H.o _).symm l)
    · exact .inr (.inr ⟨c, d, a, b⟩)
    · exact .inr (.inl ⟨c, d, a, b⟩)
  noself := by
    rintro g t t' (l | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩)
    · exact H.o.noself l.1
    · exact H.xy (a.symm.trans c)
    · exact H.xy (c.symm.trans a)
  one := by
    rintro g t h t' h' t'' (l | l) (l' | l')
    · exact H.o.one l.1 l'.1
    · rcases l' with ⟨a, b, _⟩ | ⟨a, b, _⟩
      · exact ((H.old l).1 ⟨a, b⟩).elim
      · exact ((H.old l).2 ⟨a, b⟩).elim
    · rcases l with ⟨a, b, _⟩ | ⟨a, b, _⟩
      · exact ((H.old l').1 ⟨a, b⟩).elim
      · exact ((H.old l').2 ⟨a, b⟩).elim
    · rcases l with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rcases l' with ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩
      · exact ⟨c.trans c'.symm, d.trans d'.symm⟩
      · exact (H.xy (a.symm.trans a')).elim
      · exact (H.xy (a'.symm.trans a)).elim
      · exact ⟨c.trans c'.symm, d.trans d'.symm⟩
  deg2 h n a b l r := H.o.deg2 (H.act.1 h).1 n a b (l.imp id H.nb) (r.imp id H.nb)
  deg3 h n n' n'' a b c l := H.o.deg3 (H.act.1 h).1 n n' n'' a b c (l.imp (·.imp id H.nb) (·.imp id H.nb))
  host2 h h' := H.o.host2 (H.act.1 h).1 (H.act.1 h').1
  host3 h h' h'' := H.o.host3 (H.act.1 h).1 (H.act.1 h').1 (H.act.1 h'').1

/-- The unmarked labels have no neighbours besides those on the interval. -/
theorem Sh.nbu (H : Sh X u v x y s a b r) {g} (c : Cf X u g) : g = x ∨ g = v := by
  obtain ⟨t, r', l⟩ := unmarked_nb H.hu c
  have : t = a ∨ t = !a := by cases t <;> cases a <;> simp
  rcases this with rfl | rfl
  · exact .inl (H.o.one l (H.o.symm H.L1)).1
  · exact .inr (H.o.one l H.L2).1
theorem Sh.nbv (H : Sh X u v x y s a b r) {g} (c : Cf X v g) : g = y ∨ g = u := by
  obtain ⟨t, r', l⟩ := unmarked_nb H.hv c
  have : t = b ∨ t = !b := by cases t <;> cases b <;> simp
  rcases this with rfl | rfl
  · exact .inr (H.o.one l (H.o.symm H.L2)).1
  · exact .inl (H.o.one l H.L3).1

open Classical in
/-- Undo the shortening on one visit. -/
noncomputable def uns (u v x y : V) (s a b r : Bool) (e : Arc V) : List (Arc V) :=
  if e.w = .lk s y r ∧ e.g = x then
    [⟨x, e.p, e.q, .lk s u a⟩, ⟨u, 0, 0, .lk (!a) v b⟩, ⟨v, 0, 0, .lk (!b) y r⟩]
  else if e.w = .lk r x s ∧ e.g = y then
    [⟨y, e.p, e.q, .lk r v (!b)⟩, ⟨v, 0, 0, .lk b u (!a)⟩, ⟨u, 0, 0, .lk a x s⟩]
  else [e]

/-- `e` uses the new link. -/
def UseN (x y : V) (s r : Bool) (e : Arc V) : Prop :=
  (e.w = .lk s y r ∧ e.g = x) ∨ (e.w = .lk r x s ∧ e.g = y)

theorem uns_marks (e : Arc V) (m : V × Nat) : m ∈ (uns u v x y s a b r e).flatMap vm ↔
    m ∈ vm e ∨ (UseN x y s r e ∧ (m = (u, 0) ∨ m = (v, 0))) := by
  have V0 : ∀ (g : V) w, vm ⟨g, 0, 0, w⟩ = [(g, 0)] := by intro g w; simp [vm]
  unfold uns
  split
  · next h =>
    have : vm (⟨x, e.p, e.q, .lk s u a⟩ : Arc V) = vm e := by simp [vm, h.2]
    simp only [List.flatMap_cons, List.flatMap_nil, V0, this, List.mem_append, List.mem_singleton,
      List.append_nil, UseN, h, and_self, true_or, true_and]
  · split
    · next h =>
      have : vm (⟨y, e.p, e.q, .lk r v (!b)⟩ : Arc V) = vm e := by simp [vm, h.2]
      simp only [List.flatMap_cons, List.flatMap_nil, V0, this, List.mem_append, List.mem_singleton,
        List.append_nil, UseN, h, and_self, or_true, true_and]
      constructor <;> (rintro (h | h | h) <;> simp [h])
    · next h h' => simp [UseN, h, h']

theorem Sh.stp (H : Sh X u v x y s a b r) {w g p h q} (st : Stp (shorten X u v x y s r) w g p h q)
    (n : ¬ (w = .lk s y r ∧ g = x)) (n' : ¬ (w = .lk r x s ∧ g = y)) : Stp X w g p h q := by
  cases w with
  | col c => exact ⟨(H.act.1 st.1).1, (H.act.1 st.2.1).1, st.2.2⟩
  | lk t k t' =>
    obtain ⟨rfl, l, e⟩ := st
    rcases l with l | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, l.1, e⟩
    · exact (n ⟨rfl, rfl⟩).elim
    · exact (n' ⟨rfl, rfl⟩).elim

theorem not_bad_flip {V : Type u} (s : Bool) (h : V) (t : Bool) (h' : V) (t' : Bool) :
    ¬ Bad (.lk s h t) (.lk (!t) h' t') := by
  rintro (⟨c, e, _⟩ | ⟨_, _, _, _, _, e, e'⟩)
  · cases e
  · injection e with _ _ h; injection e' with h'; subst h; cases t <;> cases h'

theorem bad_lk {V : Type u} {s : Bool} {h : V} {t : Bool} {w : Wt V} :
    Bad (.lk s h t) w ↔ ∃ h' t', w = .lk t h' t' := by
  constructor
  · rintro (⟨c, e, _⟩ | ⟨_, _, _, h', t', e, e'⟩)
    · cases e
    · cases e; exact ⟨h', t', e'⟩
  · rintro ⟨h', t', e⟩; exact .inr ⟨s, h, t, h', t', rfl, e⟩

theorem bad_dep {V : Type u} {v : Wt V} {s : Bool} {h : V} {t : Bool} {h' : V} {t' : Bool} :
    Bad v (.lk s h t) → Bad v (.lk s h' t') := by
  rintro (⟨c, _, e⟩ | ⟨s1, h1, r1, h2, t2, e, e'⟩)
  · cases e
  · cases e'; exact .inr ⟨s1, h1, s, h', t', e, rfl⟩

/-- The last visit of an expansion continues where the original did. -/
theorem Sh.last (H : Sh X u v x y s a b r) {e : Arc V} {h q}
    (st : Stp (shorten X u v x y s r) e.w e.g e.q h q) :
    ∃ z : Arc V, (∀ d, lst d (uns u v x y s a b r e) = z) ∧ Stp X z.w z.g z.q h q ∧
      ∀ w, Bad z.w w → Bad e.w w := by
  unfold uns
  split
  · next c =>
    refine ⟨_, fun _ => rfl, ?_, fun w => ?_⟩
    · rw [c.1] at st; exact ⟨st.1, by rw [← st.1]; exact H.L3, (endp_zero H.hv.1 _).symm, st.2.2.2⟩
    · rw [c.1]; simp only [bad_lk]; exact id
  · split
    · next c =>
      refine ⟨_, fun _ => rfl, ?_, fun w => ?_⟩
      · rw [c.1] at st; exact ⟨st.1, by rw [← st.1]; exact H.o.symm H.L1, (endp_zero H.hu.1 _).symm, st.2.2.2⟩
      · rw [c.1]; simp only [bad_lk]; exact id
    · next c c' => exact ⟨e, fun _ => rfl, H.stp st c c', fun _ => id⟩

theorem Sh.first (H : Sh X u v x y s a b r) {z e : Arc V} (st : Stp X z.w z.g z.q e.g e.p)
    (nb : ¬ Bad z.w e.w) {h q} (st' : Stp (shorten X u v x y s r) e.w e.g e.q h q) :
    Run (Rel X) z (uns u v x y s a b r e) := by
  unfold uns
  split
  · next c =>
    rw [c.1, c.2] at st'; rw [c.1] at nb; rw [c.2] at st
    refine ⟨⟨st, fun h => nb (bad_dep h)⟩, ⟨⟨rfl, H.L1, st'.2.2.1, (endp_zero H.hu.1 _).symm⟩, not_bad_flip _ _ _ _ _⟩,
      ⟨⟨rfl, H.L2, (endp_zero H.hu.1 _).symm, (endp_zero H.hv.1 _).symm⟩, not_bad_flip _ _ _ _ _⟩, trivial⟩
  · split
    · next c =>
      rw [c.1, c.2] at st'; rw [c.1] at nb; rw [c.2] at st
      refine ⟨⟨st, fun h => nb (bad_dep h)⟩, ⟨⟨rfl, H.o.symm H.L3, st'.2.2.1, (endp_zero H.hv.1 _).symm⟩, ?_⟩,
        ⟨⟨rfl, H.o.symm H.L2, (endp_zero H.hv.1 _).symm, (endp_zero H.hu.1 _).symm⟩, ?_⟩, trivial⟩
      · have := not_bad_flip (V := V) r v (!b) u (!a); rwa [Bool.not_not] at this
      · have := not_bad_flip (V := V) b u (!a) x s; rwa [Bool.not_not] at this
    · exact ⟨⟨st, nb⟩, trivial⟩

theorem Sh.once (H : Sh X u v x y s a b r) {Cs} (S : Sol (shorten X u v x y s r) Cs) :
    Cs.flatten.Pairwise fun e f => ¬ (UseN x y s r e ∧ UseN x y s r f) := by
  refine S.pw.imp_of_mem ?_
  have key : ∀ {e}, e ∈ Cs.flatten → ∀ {t h t'}, e.w = .lk t h t' → e.q = endp (X.len e.g) t := by
    intro e he t h t' ew
    obtain ⟨_, _, st, _⟩ := S.next he
    rw [ew] at st; exact st.2.2.1
  rintro e f he hf dj ⟨e' | e', f' | f'⟩
  · refine dj _ (q_mem e) ?_
    have := q_mem f
    rwa [key hf f'.1, f'.2, ← e'.2, ← key he e'.1] at this
  · exact S.link_once he hf e'.1 f'.2 f'.1
  · exact S.link_once he hf e'.1 f'.2 f'.1
  · refine dj _ (q_mem e) ?_
    have := q_mem f
    rwa [key hf f'.1, f'.2, ← e'.2, ← key he e'.1] at this

theorem Sh.red (H : Sh X u v x y s a b r) : Red X (shorten X u v x y s r) 1 0 := by
  have o := H.o
  have ua : u ∈ X.act := o.lk_act' H.L1
  have va : v ∈ X.act := o.lk_act H.L3
  refine ⟨fun I h => ?_, fun Q h => ?_, fun Cs h => ?_⟩
  · have hI : Ind X I := ⟨h.1, fun g hg => (H.act.1 (h.2.1 g hg)).1, h.2.2.imp_of_mem (by
      intro g k hg hk nc c
      have a1 := (H.act.1 (h.2.1 g hg)).2
      have a2 := (H.act.1 (h.2.1 k hk)).2
      exact nc (c.imp id fun ⟨s, r, l⟩ => ⟨s, r, .inl ⟨l, by simpa using a1, by simpa using a2⟩⟩))⟩
    have nu : u ∉ I := fun hu => (H.act.1 (h.2.1 u hu)).2.1 rfl
    have nv : v ∉ I := fun hv => (H.act.1 (h.2.1 v hv)).2.2 rfl
    rcases Classical.em (x ∈ I) with hx | hx
    · refine ⟨v :: I, ind_cons o hI va nv ?_, rfl⟩
      intro g hg c
      rcases H.nbv c with rfl | rfl
      · have pw := h.2.2
        have c1 : Cf (shorten X u v x g s r) x g := .inr ⟨s, r, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
        exact h.nc H.ok hx hg H.xy c1
      · exact nu hg
    · refine ⟨u :: I, ind_cons o hI ua nu ?_, rfl⟩
      intro g hg c
      rcases H.nbu c with rfl | rfl
      · exact hx hg
      · exact nv hg
  · classical
    let φ : Rs V → Rs V := fun q => if q.Valid X then q else .lk x s u a
    have φv : ∀ q, (φ q).Valid X := by
      intro q; simp only [φ]; split
      · assumption
      · exact H.L1
    have φc : ∀ q ∈ Q, ∀ g, q.Cov (shorten X u v x y s r) g →
        (φ q).Cov X g ∨ (¬ q.Valid X ∧ (g = x ∨ g = y)) := by
      intro q hq g c
      rcases Classical.em (q.Valid X) with hv | hv
      · left; simp only [φ, hv, if_true]; cases q <;> exact c
      · right; refine ⟨hv, ?_⟩
        have := h.1 q hq
        cases q with
        | lk g t h t' =>
          rcases this with l | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
          · exact (hv l.1).elim
          · exact c
          · exact c.symm
        | _ => exact (hv trivial).elim
    rcases Classical.em (∃ q ∈ Q, ¬ q.Valid X) with ⟨q0, hq0, nv0⟩ | hall
    · refine ⟨.lk v (!b) y r :: Q.map φ, ⟨?_, ?_⟩, by simp⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact H.L3
        · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hq; exact φv q
      · intro g hg
        have h0 : φ q0 = .lk x s u a := by simp [φ, nv0]
        have m0 : Rs.lk x s u a ∈ Q.map φ := h0 ▸ List.mem_map_of_mem hq0
        rcases Classical.em (g = v ∨ g = y) with e | e
        · exact ⟨_, List.mem_cons_self, e⟩
        rcases Classical.em (g = x ∨ g = u) with e' | e'
        · exact ⟨_, List.mem_cons_of_mem _ m0, e'⟩
        obtain ⟨q, hq, c⟩ := h.2 g (H.act.2 ⟨hg, fun h => e' (.inr h), fun h => e (.inl h)⟩)
        rcases φc q hq g c with c | ⟨_, rfl | rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hq), c⟩
        · exact (e' (.inl rfl)).elim
        · exact (e (.inr rfl)).elim
    · refine ⟨.lk u (!a) v b :: Q.map φ, ⟨?_, ?_⟩, by simp⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact H.L2
        · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hq; exact φv q
      · intro g hg
        rcases Classical.em (g = u ∨ g = v) with e | e
        · exact ⟨_, List.mem_cons_self, e⟩
        obtain ⟨q, hq, c⟩ := h.2 g (H.act.2 ⟨hg, fun h => e (.inl h), fun h => e (.inr h)⟩)
        rcases φc q hq g c with c | ⟨n, _⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hq), c⟩
        · exact (hall ⟨q, hq, n⟩).elim
  · classical
    have ok := H.ok
    have ne0 : ∀ e : Arc V, (uns u v x y s a b r e).length = 1 + 2 * (if UseN x y s r e then 1 else 0) := by
      intro e; unfold uns UseN
      split
      · next c => simp [c]
      · split
        · next c => simp [c]
        · next c c' => simp [c, c']
    have away : ∀ e ∈ Cs.flatten, (u, 0) ∉ vm e ∧ (v, 0) ∉ vm e := by
      intro e he
      have := (H.act.1 (h.act ok he).1).2
      exact ⟨fun m => this.1 (mem_vm.1 m).1.symm, fun m => this.2 (mem_vm.1 m).1.symm⟩
    refine ⟨_, h.expand (uns u v x y s a b r) ?_ ?_ ?_ ?_, by simp, ?_⟩
    · intro e; rw [ne0]; omega
    · rintro e f ⟨st, nb⟩ ⟨c, st', _⟩ d
      obtain ⟨z, hz, sz, bz⟩ := H.last st
      rw [hz]
      exact H.first sz (fun h => nb (bz _ h)) st'
    · intro e he
      obtain ⟨a1, a2⟩ := away e he
      have V0 : ∀ (g : V) w, vm ⟨g, 0, 0, w⟩ = [(g, 0)] := by intro g w; simp [vm]
      have uv := H.uv
      unfold uns
      split
      · next c =>
        have : vm (⟨x, e.p, e.q, .lk s u a⟩ : Arc V) = vm e := by simp [vm, c.2]
        simp only [List.flatMap_cons, List.flatMap_nil, V0, this, List.append_nil, List.nodup_append]
        refine ⟨vm_nodup e, by simpa using uv, ?_⟩
        rintro m hm n hn rfl
        simp only [List.mem_append, List.mem_singleton] at hn
        rcases hn with rfl | rfl
        · exact a1 hm
        · exact a2 hm
      · split
        · next c =>
          have : vm (⟨y, e.p, e.q, .lk r v (!b)⟩ : Arc V) = vm e := by simp [vm, c.2]
          simp only [List.flatMap_cons, List.flatMap_nil, V0, this, List.append_nil, List.nodup_append]
          refine ⟨vm_nodup e, by simpa using uv.symm, ?_⟩
          rintro m hm n hn rfl
          simp only [List.mem_append, List.mem_singleton] at hn
          rcases hn with rfl | rfl
          · exact a2 hm
          · exact a1 hm
        · simpa using vm_nodup e
    · refine (h.pw.and (H.once h)).imp_of_mem ?_
      rintro e f he hf ⟨dj, on⟩ m m1 m2
      rw [uns_marks] at m1 m2
      rcases m1 with m1 | ⟨u1, m1⟩ <;> rcases m2 with m2 | ⟨u2, m2⟩
      · exact dj m m1 m2
      · rcases m2 with rfl | rfl
        · exact (away e he).1 m1
        · exact (away e he).2 m1
      · rcases m1 with rfl | rfl
        · exact (away f hf).1 m2
        · exact (away f hf).2 m2
      · exact on ⟨u1, u2⟩
    · have c := cost_expand ne0 Cs (u := fun e => if UseN x y s r e then 1 else 0) (by
        intro e _; unfold uns UseN
        split
        · next c => simp [c, gp]
        · split
          · next c => simp [c, gp]
          · next c c' => simp [c, c'])
      have c2 := sum_le_one (H.once h)
      have c3 : base (shorten X u v x y s r) ≤ base X := by
        have := sum_remove_list X.len [u, v] o.nd (by simpa using H.uv) (by simp [ua, va])
        have e : base (shorten X u v x y s r) + ([u, v].map X.len).sum = base X := by
          simpa [base, shorten, del] using this
        omega
      omega

end Tuza
