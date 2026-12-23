/-
Section 3 of Five.tex, part 3: two marked chains joined through one unmarked label become one
chain with one more even interval.
-/
import Shorten
namespace Tuza
universe u
variable {V : Type u}

/-- Position `i` of a chain `0..n`, read towards its `true` end (`s = true`) or away from it. -/
def ori (s : Bool) (n i : Nat) : Nat := match s with | true => i | false => n - i

theorem ori_le {s n i} (h : i ≤ n) : ori s n i ≤ n := by cases s <;> simp only [ori] <;> omega
theorem ori_ori {s n i} (h : i ≤ n) : ori s n (ori s n i) = i := by cases s <;> simp only [ori] <;> omega

structure Fu (X : St V) (u x y : V) (a s r : Bool) : Prop where
  o : OK X
  hu : Unmarked X u
  L : X.lk u a x s
  L' : X.lk u (!a) y r
  xy : x ≠ y
  nc : ¬ Cf X x y
  mx : ∀ i, i ≤ X.len x → ∃ c, X.at_ x c = some i
  my : ∀ i, i ≤ X.len y → ∃ c, X.at_ y c = some i

open Classical in
/-- The end of an old group behind an end of a new group. -/
noncomputable def rho (x y : V) (s r : Bool) (g : V) (t : Bool) : V × Bool :=
  if g = x then (match t with | true => (y, !r) | false => (x, !s)) else (g, t)

open Classical in
/-- The old position behind a new position. -/
noncomputable def pos (X : St V) (x y : V) (s r : Bool) (g : V) (p : Nat) : V × Nat :=
  if g = x then (if p ≤ X.len x then (x, ori s (X.len x) p) else (y, ori (!r) (X.len y) (p - (X.len x + 1))))
  else (g, p)

open Classical in
noncomputable def fuse (X : St V) (u x y : V) (s r : Bool) : St V where
  act := (del X [u, y]).act
  len g := if g = x then X.len x + 1 + X.len y else X.len g
  at_ g c := if g = x then
      (match X.at_ x c with
       | some i => some (ori s (X.len x) i)
       | none => (X.at_ y c).map fun j => X.len x + 1 + ori (!r) (X.len y) j)
    else X.at_ g c
  lk g t h t' := g ∈ (del X [u, y]).act ∧ h ∈ (del X [u, y]).act ∧
    X.lk (rho x y s r g t).1 (rho x y s r g t).2 (rho x y s r h t').1 (rho x y s r h t').2

variable {X : St V} {u x y : V} {a s r : Bool}

theorem Fu.ux (H : Fu X u x y a s r) : u ≠ x := by rintro rfl; exact H.o.noself H.L
theorem Fu.uy (H : Fu X u x y a s r) : u ≠ y := by rintro rfl; exact H.o.noself H.L'

theorem Fu.act (_ : Fu X u x y a s r) {g} : g ∈ (fuse X u x y s r).act ↔ g ∈ X.act ∧ g ≠ u ∧ g ≠ y := by
  have := @mem_del V X [u, y] g
  simpa [fuse] using this

theorem Fu.xa (H : Fu X u x y a s r) : x ∈ (fuse X u x y s r).act :=
  H.act.2 ⟨H.o.lk_act' H.L, H.ux.symm, H.xy⟩

theorem fuse_len_x : (fuse X u x y s r).len x = X.len x + 1 + X.len y := by simp [fuse]
theorem fuse_len {g} (h : g ≠ x) : (fuse X u x y s r).len g = X.len g := by simp [fuse, h]
theorem pos_ne {g p} (h : g ≠ x) : pos X x y s r g p = (g, p) := by simp [pos, h]
theorem pos_lo {p} (h : p ≤ X.len x) : pos X x y s r x p = (x, ori s (X.len x) p) := by simp [pos, h]
theorem pos_hi {p} (h : ¬ p ≤ X.len x) :
    pos X x y s r x p = (y, ori (!r) (X.len y) (p - (X.len x + 1))) := by simp [pos, h]

theorem Fu.pos_act (H : Fu X u x y a s r) {g p} (h : g ∈ (fuse X u x y s r).act) :
    (pos X x y s r g p).1 ∈ X.act ∧ (pos X x y s r g p).1 ≠ u := by
  rcases Classical.em (g = x) with rfl | n
  · rcases Classical.em (p ≤ X.len g) with l | l
    · rw [pos_lo l]; exact ⟨H.o.lk_act' H.L, H.ux.symm⟩
    · rw [pos_hi l]; exact ⟨H.o.lk_act' H.L', H.uy.symm⟩
  · rw [pos_ne n]; exact ⟨(H.act.1 h).1, (H.act.1 h).2.1⟩

theorem Fu.at (H : Fu X u x y a s r) {g c p} (h : g ∈ (fuse X u x y s r).act) :
    (fuse X u x y s r).at_ g c = some p ↔
      p ≤ (fuse X u x y s r).len g ∧ X.at_ (pos X x y s r g p).1 c = some (pos X x y s r g p).2 := by
  have xa := H.o.lk_act' H.L
  have ya := H.o.lk_act' H.L'
  rcases Classical.em (g = x) with rfl | n
  · rw [fuse_len_x]
    simp only [fuse, if_true]
    constructor
    · intro e
      split at e
      · next i hi =>
        have := H.o.pos_le xa hi
        cases e
        have l := ori_le (s := s) this
        rw [pos_lo l, ori_ori this]; exact ⟨by omega, hi⟩
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
        have := H.o.pos_le ya hj
        have l := ori_le (s := !r) this
        rw [pos_hi (by omega), show X.len g + 1 + ori (!r) (X.len y) j - (X.len g + 1) = ori (!r) (X.len y) j by omega,
          ori_ori this]
        exact ⟨by omega, hj⟩
    · rintro ⟨l, e⟩
      rcases Classical.em (p ≤ X.len g) with l' | l'
      · rw [pos_lo l'] at e; simp only at e; rw [e]; simp only [ori_ori l']
      · rw [pos_hi l'] at e; simp only at e
        have : X.at_ g c = none := by
          cases h : X.at_ g c with
          | none => rfl
          | some i => exact (H.nc (.inl ⟨c, _, _, h, e⟩)).elim
        rw [this, e]; simp only [Option.map_some, Option.some.injEq]
        rw [ori_ori (by omega)]; omega
  · rw [pos_ne n, fuse_len n]; simp only [fuse, n, if_false]
    exact ⟨fun e => ⟨H.o.pos_le (H.act.1 h).1 e, e⟩, fun e => e.2⟩

/-- Different new groups come from different old ones. -/
theorem Fu.grp (H : Fu X u x y a s r) {g h p q} (hg : g ∈ (fuse X u x y s r).act)
    (hh : h ∈ (fuse X u x y s r).act) (e : (pos X x y s r g p).1 = (pos X x y s r h q).1) : g = h := by
  have A : ∀ {g p}, g ∈ (fuse X u x y s r).act →
      (g = x ∧ ((pos X x y s r g p).1 = x ∨ (pos X x y s r g p).1 = y)) ∨
      (g ≠ x ∧ (pos X x y s r g p).1 = g ∧ g ≠ y) := by
    intro g p hg
    rcases Classical.em (g = x) with rfl | n
    · left; refine ⟨rfl, ?_⟩
      rcases Classical.em (p ≤ X.len g) with l | l
      · rw [pos_lo l]; exact .inl rfl
      · rw [pos_hi l]; exact .inr rfl
    · right; exact ⟨n, by rw [pos_ne n], (H.act.1 hg).2.2⟩
  rcases A (p := p) hg with ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases A (p := q) hh with ⟨a', b'⟩ | ⟨a', b', c'⟩
  · exact a.trans a'.symm
  · rw [e, b'] at b; exact (b.elim a' c').elim
  · rw [← e, b] at b'; exact (b'.elim a c).elim
  · exact b.symm.trans (e.trans b')

theorem Fu.inj (H : Fu X u x y a s r) {g h p q} (hg : g ∈ (fuse X u x y s r).act)
    (hh : h ∈ (fuse X u x y s r).act) (lp : p ≤ (fuse X u x y s r).len g)
    (lq : q ≤ (fuse X u x y s r).len h) (e : pos X x y s r g p = pos X x y s r h q) :
    g = h ∧ p = q := by
  have := H.grp hg hh (congrArg Prod.fst e)
  subst this
  refine ⟨rfl, ?_⟩
  rcases Classical.em (g = x) with rfl | n
  · rw [fuse_len_x] at lp lq
    rcases Classical.em (p ≤ X.len g) with l | l <;> rcases Classical.em (q ≤ X.len g) with l' | l'
    · rw [pos_lo l, pos_lo l'] at e; injection e with _ e
      have := congrArg (ori s (X.len g)) e; rwa [ori_ori l, ori_ori l'] at this
    · rw [pos_lo l, pos_hi l'] at e; injection e with e _; exact (H.xy e).elim
    · rw [pos_hi l, pos_lo l'] at e; injection e with e _; exact (H.xy e.symm).elim
    · rw [pos_hi l, pos_hi l'] at e; injection e with _ e
      have := congrArg (ori (!r) (X.len y)) e; rw [ori_ori (by omega), ori_ori (by omega)] at this; omega
  · rw [pos_ne n, pos_ne n] at e; injection e

theorem rho_ne {g t} (h : g ≠ x) : rho x y s r g t = (g, t) := by simp [rho, h]
theorem rho_f : rho x y s r x false = (x, !s) := by simp [rho]
theorem rho_t : rho x y s r x true = (y, !r) := by simp [rho]

theorem Fu.rho_inj (H : Fu X u x y a s r) {g h t t'} (hg : g ∈ (fuse X u x y s r).act)
    (hh : h ∈ (fuse X u x y s r).act) (e : rho x y s r g t = rho x y s r h t') : g = h ∧ t = t' := by
  have gy := (H.act.1 hg).2.2
  have hy := (H.act.1 hh).2.2
  have xy := H.xy
  rcases Classical.em (g = x) with e1 | n <;> rcases Classical.em (h = x) with e2 | n'
  · refine ⟨e1.trans e2.symm, ?_⟩
    rw [e1, e2] at e
    cases t <;> cases t' <;> simp only [rho_f, rho_t, Prod.mk.injEq] at e ⊢
    · exact (xy e.1).elim
    · exact (xy e.1.symm).elim
  · rw [e1, rho_ne n'] at e
    cases t <;> simp only [rho_f, rho_t, Prod.mk.injEq] at e
    · exact (n' e.1.symm).elim
    · exact (hy e.1.symm).elim
  · rw [e2, rho_ne n] at e
    cases t' <;> simp only [rho_f, rho_t, Prod.mk.injEq] at e
    · exact (n e.1).elim
    · exact (gy e.1).elim
  · rw [rho_ne n, rho_ne n'] at e; simpa using e

/-- The mark `i` of `g` has an ordinary neighbour on side `t`. -/
def Hb (X : St V) (g : V) (i : Nat) : Bool → Prop
  | false => 0 < i ∨ ∃ h r, X.lk g false h r
  | true => i < X.len g ∨ ∃ h r, X.lk g true h r

theorem Hb.of_link {X : St V} {g i t h t'} (l : X.lk g t h t') : Hb X g i t := by
  cases t <;> exact .inr ⟨h, t', l⟩

open Classical in
noncomputable def sid (X : St V) (x : V) (s r : Bool) (g : V) (p : Nat) (t : Bool) : Bool :=
  if g = x then (if p ≤ X.len x then (if s then t else !t) else (if r then !t else t)) else t

theorem sid_not {g p} : sid X x s r g p true = !(sid X x s r g p false) := by
  unfold sid; split
  · split
    · cases s <;> rfl
    · cases r <;> rfl
  · rfl

theorem Fu.nb (H : Fu X u x y a s r) {g p t} (lp : p ≤ (fuse X u x y s r).len g)
    (h : Hb (fuse X u x y s r) g p t) :
    Hb X (pos X x y s r g p).1 (pos X x y s r g p).2 (sid X x s r g p t) := by
  rcases Classical.em (g = x) with rfl | n
  · rw [fuse_len_x] at lp
    have Lx := H.o.symm H.L
    have Ly := H.o.symm H.L'
    have F : (∃ h t', (fuse X u g y s r).lk g false h t') → ∃ h t', X.lk g (!s) h t' := by
      rintro ⟨h, t', _, _, l⟩; rw [rho_f] at l; exact ⟨_, _, l⟩
    have T : (∃ h t', (fuse X u g y s r).lk g true h t') → ∃ h t', X.lk y (!r) h t' := by
      rintro ⟨h, t', _, _, l⟩; rw [rho_t] at l; exact ⟨_, _, l⟩
    rcases Classical.em (p ≤ X.len g) with l | l
    · rw [pos_lo l]; simp only [sid, l, if_true]
      cases t
      · rcases h with h | h
        · cases s <;> simp only [Hb, ori, Bool.not_false, if_true, Bool.false_eq_true, if_false]
          · exact .inl (by omega)
          · exact .inl h
        · obtain ⟨h, t', l⟩ := F h
          cases s <;> exact Hb.of_link l
      · cases s
        · exact Hb.of_link Lx
        · exact Hb.of_link Lx
    · rw [pos_hi l]; simp only [sid, l, if_true, if_false]
      cases t
      · cases r
        · exact Hb.of_link Ly
        · exact Hb.of_link Ly
      · rcases h with h | h
        · rw [fuse_len_x] at h
          cases r <;> simp only [Hb, ori, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false]
          · exact .inl (by omega)
          · exact .inl (by omega)
        · obtain ⟨h, t', l⟩ := T h
          cases r <;> exact Hb.of_link l
  · rw [pos_ne n]; simp only [sid, n, if_false]
    cases t
    · refine h.imp id ?_
      rintro ⟨h, t', _, _, l⟩; rw [rho_ne n] at l; exact ⟨_, _, l⟩
    · refine h.imp (fun h => by rwa [fuse_len n] at h) ?_
      rintro ⟨h, t', _, _, l⟩; rw [rho_ne n] at l; exact ⟨_, _, l⟩

theorem Fu.ok (H : Fu X u x y a s r) : OK (fuse X u x y s r) where
  nd := (del_ok H.o _).nd
  lk_act h := h.1
  pos_le h e := ((H.at h).1 e).1
  marked := by
    intro g hg
    rcases Classical.em (g = x) with rfl | n
    · right; intro p hp
      rw [fuse_len_x] at hp
      rcases Classical.em (p ≤ X.len g) with l | l
      · obtain ⟨c, hc⟩ := H.mx _ (ori_le (s := s) l)
        exact ⟨c, (H.at hg).2 ⟨by rw [fuse_len_x]; omega, by rw [pos_lo l]; exact hc⟩⟩
      · obtain ⟨c, hc⟩ := H.my _ (ori_le (s := !r) (i := p - (X.len g + 1)) (by omega))
        exact ⟨c, (H.at hg).2 ⟨by rw [fuse_len_x]; omega, by rw [pos_hi l]; exact hc⟩⟩
    · have := H.o.marked g (H.act.1 hg).1
      simpa [Unmarked, fuse, n] using this
  symm h := ⟨h.2.1, h.1, H.o.symm h.2.2⟩
  noself := by
    rintro g t t' ⟨_, _, l⟩
    rcases Classical.em (g = x) with rfl | n
    · cases t <;> cases t' <;> simp only [rho_f, rho_t] at l
      · exact H.o.noself l
      · exact H.nc (.inr ⟨_, _, l⟩)
      · exact H.nc (.inr ⟨_, _, H.o.symm l⟩)
      · exact H.o.noself l
    · rw [rho_ne n, rho_ne n] at l; exact H.o.noself l
  one h h' := by
    obtain ⟨e, e'⟩ := H.o.one h.2.2 h'.2.2
    exact H.rho_inj h.2.1 h'.2.1 (Prod.ext e e')
  deg2 hg n e e' l r' := by
    obtain ⟨lp, e⟩ := (H.at hg).1 e
    obtain ⟨_, e'⟩ := (H.at hg).1 e'
    have h1 := H.nb (t := false) lp l
    have h2 := H.nb (t := true) lp r'
    rw [sid_not] at h2
    revert h1 h2
    cases sid X x s r _ _ false
    · exact fun h1 h2 => H.o.deg2 (H.pos_act hg).1 n e e' h1 h2
    · exact fun h1 h2 => H.o.deg2 (H.pos_act hg).1 n e e' h2 h1
  deg3 hg n n' n'' e e' e'' l := by
    obtain ⟨lp, e⟩ := (H.at hg).1 e
    obtain ⟨_, e'⟩ := (H.at hg).1 e'
    obtain ⟨_, e''⟩ := (H.at hg).1 e''
    have : ∃ t, Hb (fuse X u x y s r) _ _ t := l.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
    obtain ⟨t, h⟩ := this
    have h1 := H.nb lp h
    revert h1
    cases sid X x s r _ _ t
    · exact fun h1 => H.o.deg3 (H.pos_act hg).1 n n' n'' e e' e'' (.inl h1)
    · exact fun h1 => H.o.deg3 (H.pos_act hg).1 n n' n'' e e' e'' (.inr h1)
  host2 hg hh n e1 e2 e3 e4 :=
    H.grp hg hh (H.o.host2 (H.pos_act hg).1 (H.pos_act hh).1 n ((H.at hg).1 e1).2 ((H.at hg).1 e2).2
      ((H.at hh).1 e3).2 ((H.at hh).1 e4).2)
  host3 hg hh hk n n' n'' e1 e2 e3 e4 e5 e6 d d' d'' :=
    H.o.host3 (H.pos_act hg).1 (H.pos_act hh).1 (H.pos_act hk).1 n n' n''
      ((H.at hg).1 e1).2 ((H.at hg).1 e2).2 ((H.at hh).1 e3).2 ((H.at hh).1 e4).2
      ((H.at hk).1 e5).2 ((H.at hk).1 e6).2 (fun e => d (H.grp hg hh e)) (fun e => d' (H.grp hh hk e))
      (fun e => d'' (H.grp hg hk e))

end Tuza
