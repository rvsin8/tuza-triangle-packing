/- Section 3 of Five.tex, part 4: counts and lifting for the fusion of two chains. -/
import Fuse
namespace Tuza
universe u
variable {V : Type u} {X : St V} {u x y : V} {a s r : Bool}

open Classical in
noncomputable def bk (x y g : V) : V := if g = y then x else g

theorem Fu.bk_act (H : Fu X u x y a s r) {g} (h : g ∈ X.act) (n : g ≠ u) :
    bk x y g ∈ (fuse X u x y s r).act := by
  unfold bk; split
  · exact H.xa
  · next h' => exact H.act.2 ⟨h, n, h'⟩

theorem Fu.lk_bk (H : Fu X u x y a s r) {g t h t'} (l : X.lk g t h t') (n : h ≠ u) :
    ∃ t1, rho x y s r (bk x y g) t1 = (g, t) := by
  rcases Classical.em (g = x) with rfl | nx
  · refine ⟨false, ?_⟩
    rw [show bk g y g = g by simp [bk, H.xy], rho_f]
    have : t ≠ s := by rintro rfl; exact n (H.o.one l (H.o.symm H.L)).1
    cases t <;> cases s <;> simp at this ⊢
  · rcases Classical.em (g = y) with rfl | ny
    · refine ⟨true, ?_⟩
      rw [show bk x g g = x by simp [bk], rho_t]
      have : t ≠ r := by rintro rfl; exact n (H.o.one l (H.o.symm H.L')).1
      cases t <;> cases r <;> simp at this ⊢
    · exact ⟨t, by rw [show bk x y g = g by simp [bk, ny], rho_ne nx]⟩

theorem Fu.col_bk (H : Fu X u x y a s r) {g c p} (h : X.at_ g c = some p) :
    ∃ q, (fuse X u x y s r).at_ (bk x y g) c = some q := by
  rcases Classical.em (g = x) with rfl | nx
  · rw [show bk g y g = g by simp [bk, H.xy]]; exact ⟨ori s (X.len g) p, by simp only [fuse, if_true, h]⟩
  · rcases Classical.em (g = y) with rfl | ny
    · rw [show bk x g g = x by simp [bk]]
      cases h' : X.at_ x c with
      | some i => exact (H.nc (.inl ⟨c, _, _, h', h⟩)).elim
      | none => exact ⟨_, by simp only [fuse, if_true, h', h, Option.map_some]; rfl⟩
    · exact ⟨p, by simp [bk, ny, fuse, nx, h]⟩

/-- Conflicts survive the fusion. -/
theorem Fu.cf (H : Fu X u x y a s r) {g h} (hg : g ∈ X.act) (hh : h ∈ X.act) (gu : g ≠ u) (hu : h ≠ u)
    (c : Cf X g h) : Cf (fuse X u x y s r) (bk x y g) (bk x y h) := by
  rcases c with ⟨c, p, q, e, e'⟩ | ⟨t, t', l⟩
  · obtain ⟨p', e⟩ := H.col_bk e
    obtain ⟨q', e'⟩ := H.col_bk e'
    exact .inl ⟨c, p', q', e, e'⟩
  · obtain ⟨t1, e1⟩ := H.lk_bk l hu
    obtain ⟨t2, e2⟩ := H.lk_bk (H.o.symm l) gu
    exact .inr ⟨t1, t2, H.bk_act hg gu, H.bk_act hh hu, by rw [e1, e2]; exact l⟩

theorem Fu.nbu (H : Fu X u x y a s r) {g} (c : Cf X u g) : g = x ∨ g = y := by
  obtain ⟨t, r', l⟩ := unmarked_nb H.hu c
  have : t = a ∨ t = !a := by cases t <;> cases a <;> simp
  rcases this with rfl | rfl
  · exact .inl (H.o.one l H.L).1
  · exact .inr (H.o.one l H.L').1

theorem Fu.pack (H : Fu X u x y a s r) (I : List V) (h : Ind (fuse X u x y s r) I) :
    ∃ J, Ind X J ∧ J.length = I.length + 1 := by
  have o := H.o
  have A : ∀ g ∈ I, g ∈ X.act ∧ g ≠ u ∧ g ≠ y := fun g hg => H.act.1 (h.2.1 g hg)
  have B : ∀ g ∈ I, bk x y g = g := fun g hg => by simp [bk, (A g hg).2.2]
  have hI : Ind X I := ⟨h.1, fun g hg => (A g hg).1, h.2.2.imp_of_mem (by
    intro g k hg hk nc c
    have := H.cf (A g hg).1 (A k hk).1 (A g hg).2.1 (A k hk).2.1 c
    rw [B g hg, B k hk] at this; exact nc this)⟩
  rcases Classical.em (x ∈ I) with hx | hx
  · refine ⟨y :: I, ind_cons o hI (o.lk_act' H.L') (fun hy => (A y hy).2.2 rfl) ?_, rfl⟩
    intro g hg c
    rcases Classical.em (g = x) with rfl | n
    · exact H.nc (c.symm o)
    · have := H.cf (o.lk_act' H.L') (A g hg).1 H.uy.symm (A g hg).2.1 c
      rw [B g hg, show bk x y y = x by simp [bk]] at this
      exact Ind.nc H.ok h hx hg (Ne.symm n) this
  · refine ⟨u :: I, ind_cons o hI (o.lk_act H.L) (fun hu => (A u hu).2.1 rfl) ?_, rfl⟩
    intro g hg c
    rcases H.nbu c with rfl | rfl
    · exact hx hg
    · exact (A g hg).2.2 rfl

noncomputable def unR (x y : V) (s r : Bool) : Rs V → Rs V
  | .lk g t h t' => .lk (rho x y s r g t).1 (rho x y s r g t).2 (rho x y s r h t').1 (rho x y s r h t').2
  | q => q

theorem rho_x (t : Bool) : (rho x y s r x t).1 = x ∨ (rho x y s r x t).1 = y := by
  cases t
  · rw [rho_f]; exact .inl rfl
  · rw [rho_t]; exact .inr rfl

theorem Fu.cover (H : Fu X u x y a s r) (Q : List (Rs V)) (h : Cvr (fuse X u x y s r) Q) :
    ∃ Q', Cvr X Q' ∧ Q'.length ≤ Q.length + 1 + 0 := by
  have v : ∀ q ∈ Q, (unR x y s r q).Valid X := by
    intro q hq
    have := h.1 q hq
    cases q with
    | lk g t h t' => exact this.2.2
    | _ => trivial
  have c : ∀ q ∈ Q, ∀ g, g ≠ x → q.Cov (fuse X u x y s r) g → (unR x y s r q).Cov X g := by
    intro q _ g n c
    cases q with
    | col k => simpa [Rs.Cov, unR, fuse, n] using c
    | lk g1 t1 g2 t2 =>
      rcases c with rfl | rfl
      · exact .inl (by rw [rho_ne n])
      · exact .inr (by rw [rho_ne n])
    | one g1 => exact c
  have cx : ∃ q ∈ Q, (unR x y s r q).Cov X x ∨ (unR x y s r q).Cov X y := by
    obtain ⟨q, hq, c⟩ := h.2 x H.xa
    refine ⟨q, hq, ?_⟩
    cases q with
    | col k =>
      obtain ⟨p, e⟩ := c
      have := ((H.at H.xa).1 e).2
      rcases Classical.em (p ≤ X.len x) with l | l
      · rw [pos_lo l] at this; exact .inl ⟨_, this⟩
      · rw [pos_hi l] at this; exact .inr ⟨_, this⟩
    | lk g1 t1 g2 t2 =>
      rcases c with rfl | rfl
      · exact (rho_x t1).imp (fun h => .inl h.symm) (fun h => .inl h.symm)
      · exact (rho_x t2).imp (fun h => .inr h.symm) (fun h => .inr h.symm)
    | one g1 => exact .inl c
  obtain ⟨q0, h0, cx⟩ := cx
  have fin : ∀ q1 : Rs V, q1.Valid X → q1.Cov X u →
      (∀ g, g = x ∨ g = y → q1.Cov X g ∨ (unR x y s r q0).Cov X g) → 
      ∃ Q', Cvr X Q' ∧ Q'.length ≤ Q.length + 1 + 0 := by
    intro q1 v1 cu c1
    refine ⟨q1 :: Q.map (unR x y s r), ⟨?_, ?_⟩, by simp⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact v1
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq; exact v q hq'
    · intro g hg
      rcases Classical.em (g = u) with rfl | gu
      · exact ⟨_, List.mem_cons_self, cu⟩
      rcases Classical.em (g = x ∨ g = y) with e | e
      · rcases c1 g e with c1 | c1
        · exact ⟨_, List.mem_cons_self, c1⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem h0), c1⟩
      · obtain ⟨q, hq, k⟩ := h.2 g (H.act.2 ⟨hg, gu, fun h => e (.inr h)⟩)
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hq), c q hq g (fun h => e (.inl h)) k⟩
  rcases cx with cx | cx
  · refine fin (.lk u (!a) y r) H.L' (.inl rfl) ?_
    rintro g (rfl | rfl)
    · exact .inr cx
    · exact .inl (.inr rfl)
  · refine fin (.lk u a x s) H.L (.inl rfl) ?_
    rintro g (rfl | rfl)
    · exact .inl (.inr rfl)
    · exact .inr cx

/-! ### Lifting through the fused interval -/

noncomputable def rw' (x y : V) (s r : Bool) (g : V) : Wt V → Wt V
  | .col c => .col c
  | .lk t h t' => .lk (rho x y s r g t).2 (rho x y s r h t').1 (rho x y s r h t').2

theorem pos_end {g t} : pos X x y s r g (endp ((fuse X u x y s r).len g) t) =
    ((rho x y s r g t).1, endp (X.len (rho x y s r g t).1) (rho x y s r g t).2) := by
  rcases Classical.em (g = x) with rfl | n
  · rw [fuse_len_x]
    cases t
    · rw [rho_f, pos_lo (by simp [endp])]
      cases s <;> simp [ori, endp]
    · rw [rho_t, pos_hi (by simp only [endp]; omega)]
      cases r <;> simp only [ori, endp, Bool.not_true, Bool.not_false, Prod.mk.injEq, true_and] <;> omega
  · rw [rho_ne n, pos_ne n, fuse_len n]

theorem Fu.stp (H : Fu X u x y a s r) {w g p h q} (st : Stp (fuse X u x y s r) w g p h q) :
    Stp X (rw' x y s r g w) (pos X x y s r g p).1 (pos X x y s r g p).2 (pos X x y s r h q).1
      (pos X x y s r h q).2 := by
  cases w with
  | col c =>
    exact ⟨(H.pos_act st.1).1, (H.pos_act st.2.1).1, ((H.at st.1).1 st.2.2.1).2, ((H.at st.2.1).1 st.2.2.2).2⟩
  | lk t k t' =>
    obtain ⟨rfl, l, rfl, rfl⟩ := st
    rw [pos_end, pos_end]
    exact ⟨rfl, l.2.2, rfl, rfl⟩

open Classical in
noncomputable def unf (X : St V) (u x y : V) (a s r : Bool) (e : Arc V) : List (Arc V) :=
  let P := pos X x y s r e.g e.p
  let Q := pos X x y s r e.g e.q
  let w := rw' x y s r e.g e.w
  if P.1 = Q.1 then [⟨Q.1, P.2, Q.2, w⟩]
  else if P.1 = x then
    [⟨P.1, P.2, endp (X.len x) s, .lk s u a⟩, ⟨u, 0, 0, .lk (!a) y r⟩, ⟨Q.1, endp (X.len y) r, Q.2, w⟩]
  else [⟨P.1, P.2, endp (X.len y) r, .lk r u (!a)⟩, ⟨u, 0, 0, .lk a x s⟩, ⟨Q.1, endp (X.len x) s, Q.2, w⟩]

/-- The visit passes through the fused interval. -/
def Crs (X : St V) (x y : V) (s r : Bool) (e : Arc V) : Prop :=
  (pos X x y s r e.g e.p).1 ≠ (pos X x y s r e.g e.q).1

theorem crs_iff (xy : x ≠ y) (e : Arc V) : Crs X x y s r e ↔
    e.g = x ∧ ((e.p ≤ X.len x ∧ ¬ e.q ≤ X.len x) ∨ (¬ e.p ≤ X.len x ∧ e.q ≤ X.len x)) := by
  obtain ⟨g, p, q, w⟩ := e
  unfold Crs; simp only
  rcases Classical.em (g = x) with rfl | n
  · rcases Classical.em (p ≤ X.len g) with l | l <;> rcases Classical.em (q ≤ X.len g) with l' | l' <;>
      simp [pos, l, l', xy, xy.symm]
  · simp [pos_ne n, n]

/-- The three possible shapes of an expansion. -/
theorem Fu.shape (H : Fu X u x y a s r) (e : Arc V) :
    (¬ Crs X x y s r e ∧ unf X u x y a s r e = [⟨(pos X x y s r e.g e.q).1, (pos X x y s r e.g e.p).2,
      (pos X x y s r e.g e.q).2, rw' x y s r e.g e.w⟩]) ∨
    (Crs X x y s r e ∧ e.g = x ∧ e.p ≤ X.len x ∧ ¬ e.q ≤ X.len x ∧ unf X u x y a s r e =
      [⟨x, ori s (X.len x) e.p, endp (X.len x) s, .lk s u a⟩, ⟨u, 0, 0, .lk (!a) y r⟩,
       ⟨y, endp (X.len y) r, ori (!r) (X.len y) (e.q - (X.len x + 1)), rw' x y s r x e.w⟩]) ∨
    (Crs X x y s r e ∧ e.g = x ∧ ¬ e.p ≤ X.len x ∧ e.q ≤ X.len x ∧ unf X u x y a s r e =
      [⟨y, ori (!r) (X.len y) (e.p - (X.len x + 1)), endp (X.len y) r, .lk r u (!a)⟩, ⟨u, 0, 0, .lk a x s⟩,
       ⟨x, endp (X.len x) s, ori s (X.len x) e.q, rw' x y s r x e.w⟩]) := by
  rcases Classical.em (Crs X x y s r e) with c | c
  · obtain ⟨g, p, q, w⟩ := e
    have c' := (crs_iff H.xy _).1 c
    simp only at c'
    obtain ⟨rfl, ⟨l, l'⟩ | ⟨l, l'⟩⟩ := c'
    · right; left
      refine ⟨c, rfl, l, l', ?_⟩
      simp only [unf, pos_lo l, pos_hi l', H.xy, if_false, if_true]
    · right; right
      refine ⟨c, rfl, l, l', ?_⟩
      simp only [unf, pos_lo l', pos_hi l, H.xy.symm, if_false]
  · left; refine ⟨c, ?_⟩
    have : (pos X x y s r e.g e.p).1 = (pos X x y s r e.g e.q).1 := Classical.not_not.1 c
    simp only [unf, this, if_true]

theorem Fu.last (H : Fu X u x y a s r) {e : Arc V} {h q} (st : Stp (fuse X u x y s r) e.w e.g e.q h q) :
    ∃ z : Arc V, (∀ d, lst d (unf X u x y a s r e) = z) ∧
      Stp X z.w z.g z.q (pos X x y s r h q).1 (pos X x y s r h q).2 ∧ z.w = rw' x y s r e.g e.w := by
  have := H.stp st
  rcases H.shape e with ⟨_, e1⟩ | ⟨_, eg, l, l', e1⟩ | ⟨_, eg, l, l', e1⟩ <;> rw [e1]
  · exact ⟨_, fun _ => rfl, this, rfl⟩
  · refine ⟨_, fun _ => rfl, ?_, by rw [eg]⟩
    rw [eg, pos_hi l'] at this; exact this
  · refine ⟨_, fun _ => rfl, ?_, by rw [eg]⟩
    rw [eg, pos_lo l'] at this; exact this

theorem Fu.first (H : Fu X u x y a s r) {b z e : Arc V} (sb : Stp (fuse X u x y s r) b.w b.g b.q e.g e.p)
    (nb : ¬ Bad b.w e.w) (st : Stp X z.w z.g z.q (pos X x y s r e.g e.p).1 (pos X x y s r e.g e.p).2)
    (zw : z.w = rw' x y s r b.g b.w) {h q} (se : Stp (fuse X u x y s r) e.w e.g e.q h q) :
    Run (Rel X) z (unf X u x y a s r e) := by
  have se' := H.stp se
  have ea := (se.src H.ok).1
  -- arrival by a link
  have arr : ∀ {t k t'}, z.w = .lk t k t' → ∃ t1 t2, b.w = .lk t1 e.g t2 ∧ t' = (rho x y s r e.g t2).2 ∧
      (pos X x y s r e.g e.p).1 = (rho x y s r e.g t2).1 := by
    intro t k t' hz
    cases hb : b.w with
    | col c => rw [hb] at zw; rw [zw] at hz; cases hz
    | lk t1 k1 t2 =>
      rw [hb] at zw sb
      rw [zw] at hz
      obtain ⟨rfl, _, _, ep⟩ := sb
      injection hz with _ _ hz
      exact ⟨t1, t2, rfl, hz.symm, by rw [ep, pos_end]⟩
  have dep : ∀ {t k t'}, e.w = .lk t k t' → (pos X x y s r e.g e.q).1 = (rho x y s r e.g t).1 := by
    intro t k t' hw
    rw [hw] at se; obtain ⟨_, _, ep, _⟩ := se
    rw [ep, pos_end]
  rcases H.shape e with ⟨c, e1⟩ | ⟨_, eg, l, l', e1⟩ | ⟨_, eg, l, l', e1⟩ <;> rw [e1]
  · have c := Classical.not_not.1 c
    refine ⟨⟨by rw [← c]; exact st, ?_⟩, trivial⟩
    rintro (⟨k, h1, h2⟩ | ⟨t, k, t', k', t'', h1, h2⟩)
    · apply nb; left; refine ⟨k, ?_, ?_⟩
      · rw [zw] at h1; cases hb : b.w <;> rw [hb] at h1 <;> simp only [rw'] at h1 <;> cases h1; rfl
      · cases hb : e.w <;> simp only [hb, rw'] at h2 <;> cases h2; rfl
    · obtain ⟨t1, t2, h3, h4, h5⟩ := arr h1
      cases he : e.w with
      | col c => simp only [he, rw'] at h2; cases h2
      | lk t3 k3 t4 =>
        simp only [he, rw'] at h2; injection h2 with h2 _ _
        have := H.rho_inj ea ea (Prod.ext (h5.symm.trans (c.trans (dep he))) (h4.symm.trans h2.symm))
        apply nb; rw [h3, he, this.2]; exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
  · rw [eg] at st arr dep
    rw [pos_lo l] at st arr; rw [pos_hi l'] at dep
    refine ⟨⟨st, ?_⟩, ⟨⟨rfl, H.o.symm H.L, rfl, (endp_zero H.hu.1 _).symm⟩, not_bad_flip _ _ _ _ _⟩,
      ⟨⟨rfl, H.L', (endp_zero H.hu.1 _).symm, rfl⟩, ?_⟩, trivial⟩
    · rintro (⟨k, h1, h2⟩ | ⟨t, k, t', k', t'', h1, h2⟩)
      · cases h2
      · obtain ⟨t1, t2, _, h4, h5⟩ := arr h1
        injection h2 with h2 _ _
        cases t2
        · rw [rho_f] at h4; rw [← h2] at h4; cases s <;> cases h4
        · rw [rho_t] at h5; exact H.xy h5
    · rw [bad_lk]; rintro ⟨k, t', h2⟩
      cases he : e.w with
      | col c => simp only [he, rw'] at h2; cases h2
      | lk t3 k3 t4 =>
        simp only [he, rw'] at h2; injection h2 with h2 _ _
        have h5 := dep he
        cases t3
        · rw [rho_f] at h5; exact H.xy h5.symm
        · rw [rho_t] at h2; cases r <;> cases h2
  · rw [eg] at st arr dep
    rw [pos_hi l] at st arr; rw [pos_lo l'] at dep
    refine ⟨⟨st, ?_⟩, ⟨⟨rfl, H.o.symm H.L', rfl, (endp_zero H.hu.1 _).symm⟩, ?_⟩,
      ⟨⟨rfl, H.L, (endp_zero H.hu.1 _).symm, rfl⟩, ?_⟩, trivial⟩
    · rintro (⟨k, h1, h2⟩ | ⟨t, k, t', k', t'', h1, h2⟩)
      · cases h2
      · obtain ⟨t1, t2, _, h4, h5⟩ := arr h1
        injection h2 with h2 _ _
        cases t2
        · rw [rho_f] at h5; exact H.xy h5.symm
        · rw [rho_t] at h4; rw [← h2] at h4; cases r <;> cases h4
    · have := not_bad_flip r u (!a) x s; rwa [Bool.not_not] at this
    · rw [bad_lk]; rintro ⟨k, t', h2⟩
      cases he : e.w with
      | col c => simp only [he, rw'] at h2; cases h2
      | lk t3 k3 t4 =>
        simp only [he, rw'] at h2; injection h2 with h2 _ _
        have h5 := dep he
        cases t3
        · rw [rho_f] at h2; cases s <;> cases h2
        · rw [rho_t] at h5; exact H.xy h5

theorem mem_vm' {g : V} {p q w} {m : V × Nat} :
    m ∈ vm (⟨g, p, q, w⟩ : Arc V) ↔ m.1 = g ∧ min p q ≤ m.2 ∧ m.2 ≤ max p q := mem_vm

theorem Fu.marks (H : Fu X u x y a s r) {e : Arc V} (lp : e.p ≤ (fuse X u x y s r).len e.g)
    (lq : e.q ≤ (fuse X u x y s r).len e.g) {m} (h : m ∈ (unf X u x y a s r e).flatMap vm) :
    (∃ i, (e.g, i) ∈ vm e ∧ i ≤ (fuse X u x y s r).len e.g ∧ m = pos X x y s r e.g i) ∨
      (m = (u, 0) ∧ Crs X x y s r e) := by
  obtain ⟨g, p, q, w⟩ := e
  simp only at lp lq
  have lo : ∀ {i}, g = x → i ≤ X.len x → min p q ≤ ori s (X.len x) i ∧ ori s (X.len x) i ≤ max p q → m = (x, i) →
      (∃ i, (g, i) ∈ vm (⟨g, p, q, w⟩ : Arc V) ∧ i ≤ (fuse X u x y s r).len g ∧ m = pos X x y s r g i) := by
    rintro i rfl l h' rfl
    have := ori_le (s := s) l
    exact ⟨ori s (X.len g) i, mem_vm'.2 ⟨rfl, h'⟩, by rw [fuse_len_x]; omega, by rw [pos_lo this, ori_ori l]⟩
  have hi : ∀ {i}, g = x → i ≤ X.len y → min p q ≤ X.len x + 1 + ori (!r) (X.len y) i ∧
      X.len x + 1 + ori (!r) (X.len y) i ≤ max p q → m = (y, i) →
      (∃ i, (g, i) ∈ vm (⟨g, p, q, w⟩ : Arc V) ∧ i ≤ (fuse X u x y s r).len g ∧ m = pos X x y s r g i) := by
    rintro i rfl l h' rfl
    have := ori_le (s := !r) l
    refine ⟨X.len g + 1 + ori (!r) (X.len y) i, mem_vm'.2 ⟨rfl, h'⟩, by rw [fuse_len_x]; omega, ?_⟩
    rw [pos_hi (by omega), show X.len g + 1 + ori (!r) (X.len y) i - (X.len g + 1) = ori (!r) (X.len y) i by omega, ori_ori l]
  rcases H.shape ⟨g, p, q, w⟩ with ⟨c, e1⟩ | ⟨c, eg, l, l', e1⟩ | ⟨c, eg, l, l', e1⟩ <;> rw [e1] at h <;>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, mem_vm'] at h
  · left
    obtain ⟨m1, i⟩ := m
    simp only at h
    rcases Classical.em (g = x) with rfl | n
    · rw [fuse_len_x] at lp lq
      rw [crs_iff H.xy] at c; simp only [true_and] at c
      rcases Classical.em (p ≤ X.len g) with l | l <;> rcases Classical.em (q ≤ X.len g) with l' | l'
      · rw [pos_lo l, pos_lo l'] at h; obtain ⟨rfl, h⟩ := h
        refine lo rfl ?_ ?_ rfl <;> cases s <;> simp only [ori] at h ⊢ <;> omega
      · exact (c (.inl ⟨l, l'⟩)).elim
      · exact (c (.inr ⟨l, l'⟩)).elim
      · rw [pos_hi l, pos_hi l'] at h; obtain ⟨rfl, h⟩ := h
        refine hi rfl ?_ ?_ rfl <;> cases r <;> simp only [ori, Bool.not_true, Bool.not_false] at h ⊢ <;> omega
    · rw [pos_ne n, pos_ne n] at h; obtain ⟨rfl, h⟩ := h
      exact ⟨i, mem_vm'.2 ⟨rfl, h⟩, by simp only at h ⊢; omega, by rw [pos_ne n]⟩
  · simp only at eg l l'; subst eg; rw [fuse_len_x] at lp lq
    obtain ⟨m1, i⟩ := m
    simp only at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left; refine lo rfl ?_ ?_ rfl <;> cases s <;> simp only [ori, endp] at h ⊢ <;> omega
    · right; exact ⟨by rw [show i = 0 by omega], c⟩
    · left; refine hi rfl ?_ ?_ rfl <;> cases r <;> simp only [ori, endp, Bool.not_true, Bool.not_false] at h ⊢ <;> omega
  · simp only at eg l l'; subst eg; rw [fuse_len_x] at lp lq
    obtain ⟨m1, i⟩ := m
    simp only at h
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · left; refine hi rfl ?_ ?_ rfl <;> cases r <;> simp only [ori, endp, Bool.not_true, Bool.not_false] at h ⊢ <;> omega
    · right; exact ⟨by rw [show i = 0 by omega], c⟩
    · left; refine lo rfl ?_ ?_ rfl <;> cases s <;> simp only [ori, endp] at h ⊢ <;> omega

theorem dj_of_ne {e f : Arc V} (h : e.g ≠ f.g) : ∀ m ∈ vm e, m ∉ vm f :=
  fun _ h1 h2 => h ((mem_vm.1 h1).1.symm.trans (mem_vm.1 h2).1)

theorem Fu.nodup (H : Fu X u x y a s r) (e : Arc V) : ((unf X u x y a s r e).flatMap vm).Nodup := by
  have ux := H.ux; have uy := H.uy; have xy := H.xy
  rcases H.shape e with ⟨_, e1⟩ | ⟨_, _, _, _, e1⟩ | ⟨_, _, _, _, e1⟩ <;> rw [e1]
  · simpa using vm_nodup _
  · refine nodup_flatMap.2 ⟨fun a _ => vm_nodup a, .cons ?_ (.cons ?_ (.cons (by simp) .nil))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl)
      · exact dj_of_ne ux.symm
      · exact dj_of_ne xy
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b rfl; exact dj_of_ne uy
  · refine nodup_flatMap.2 ⟨fun a _ => vm_nodup a, .cons ?_ (.cons ?_ (.cons (by simp) .nil))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b (rfl | rfl)
      · exact dj_of_ne uy.symm
      · exact dj_of_ne xy.symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro b rfl; exact dj_of_ne ux

open Classical in
theorem Fu.base (H : Fu X u x y a s r) : base (fuse X u x y s r) = base X + 1 := by
  have o := H.o
  have h1 := sum_remove_list X.len [u, y] o.nd (by simpa using H.uy)
    (by simp [o.lk_act H.L, o.lk_act' H.L'])
  have h1 : ((fuse X u x y s r).act.map X.len).sum + ([u, y].map X.len).sum = (X.act.map X.len).sum := by
    simpa [fuse, del] using h1
  have h2 := sum_remove X.len H.ok.nd H.xa
  have h3 := sum_remove (fuse X u x y s r).len H.ok.nd H.xa
  have h4 : ((fuse X u x y s r).act.filter (· ≠ x)).map (fuse X u x y s r).len =
      ((fuse X u x y s r).act.filter (· ≠ x)).map X.len := by
    refine List.map_congr_left fun g hg => fuse_len ?_
    simpa using (List.mem_filter.1 hg).2
  rw [h4, fuse_len_x] at h3
  have := H.hu.1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1
  simp only [Tuza.base]
  omega

theorem Fu.red (H : Fu X u x y a s r) : Red X (fuse X u x y s r) 1 0 := by
  classical
  refine ⟨H.pack, H.cover, fun Cs h => ?_⟩
  have ok := H.ok
  have ne0 : ∀ e : Arc V, (unf X u x y a s r e).length = 1 + 2 * (if Crs X x y s r e then 1 else 0) := by
    intro e
    rcases H.shape e with ⟨c, e1⟩ | ⟨c, _, _, _, e1⟩ | ⟨c, _, _, _, e1⟩ <;> rw [e1] <;> simp [c]
  refine ⟨_, h.expand (unf X u x y a s r) ?_ ?_ (fun e _ => H.nodup e) ?_, by simp, ?_⟩
  · intro e; rw [ne0]; omega
  · rintro b e ⟨sb, nb⟩ ⟨c, se, _⟩ d
    obtain ⟨z, hz, sz, wz⟩ := H.last sb
    rw [hz]; exact H.first sb nb sz wz se
  · refine h.pw.imp_of_mem ?_
    intro e f he hf dj m m1 m2
    obtain ⟨ae, pe, qe⟩ := h.act ok he
    obtain ⟨af, pf, qf⟩ := h.act ok hf
    rcases H.marks pe qe m1 with ⟨i, hi, li, e1⟩ | ⟨e1, c1⟩ <;>
      rcases H.marks pf qf m2 with ⟨j, hj, lj, e2⟩ | ⟨e2, c2⟩
    · obtain ⟨e3, e4⟩ := H.inj ae af li lj (e1.symm.trans e2)
      rw [e3, e4] at hi; exact dj _ hi hj
    · exact (H.pos_act (p := i) ae).2 (by rw [← e1, e2])
    · exact (H.pos_act (p := j) af).2 (by rw [← e2, e1])
    · obtain ⟨g1, c1⟩ := (crs_iff H.xy _).1 c1
      obtain ⟨g2, c2⟩ := (crs_iff H.xy _).1 c2
      exact dj (x, X.len x) (mem_vm.2 ⟨g1.symm, by simp only []; omega, by simp only []; omega⟩)
        (mem_vm.2 ⟨g2.symm, by simp only []; omega, by simp only []; omega⟩)
  · have c := cost_expand ne0 Cs (u := fun _ => 0) (by
      intro e he
      obtain ⟨ae, pe, qe⟩ := h.act ok he
      rcases H.shape e with ⟨c, e1⟩ | ⟨c, eg, l, l', e1⟩ | ⟨c, eg, l, l', e1⟩ <;> rw [e1]
      · simp only [c, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gp]
        rcases Classical.em (e.g = x) with eg | n
        · rw [eg, fuse_len_x] at pe qe
          rw [crs_iff H.xy] at c; simp only [eg, true_and] at c ⊢
          rcases Classical.em (e.p ≤ X.len x) with l | l <;> rcases Classical.em (e.q ≤ X.len x) with l' | l'
          · rw [pos_lo l, pos_lo l']; cases s <;> simp only [ori] <;> omega
          · exact (c (.inl ⟨l, l'⟩)).elim
          · exact (c (.inr ⟨l, l'⟩)).elim
          · rw [pos_hi l, pos_hi l']; cases r <;> simp only [ori, Bool.not_true, Bool.not_false] <;> omega
        · rw [pos_ne n, pos_ne n]; simp
      · rw [eg, fuse_len_x] at pe qe
        simp only [c, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gp]
        cases s <;> cases r <;> simp only [ori, endp, Bool.not_true, Bool.not_false] <;> omega
      · rw [eg, fuse_len_x] at pe qe
        simp only [c, if_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gp]
        cases s <;> cases r <;> simp only [ori, endp, Bool.not_true, Bool.not_false] <;> omega)
    have z : (Cs.flatten.map fun _ : Arc V => 0).sum = 0 := by
      generalize Cs.flatten = l; induction l <;> simp_all
    rw [z] at c
    rw [H.base]; omega

/-! ### Reducing to marked groups -/

theorem del_lt {D : List V} {g} (hg : g ∈ X.act) (hD : g ∈ D) :
    (del X D).act.length < X.act.length := by
  classical
  have : ∀ l : List V, g ∈ l → (l.filter (· ∉ D)).length < l.length := by
    intro l hl
    induction l with
    | nil => cases hl
    | cons b l ih =>
      rcases Classical.em (b ∈ D) with hb | hb
      · rw [List.filter_cons_of_neg (by simpa using hb)]
        have := List.length_filter_le (p := (· ∉ D)) l
        simp only [List.length_cons]; omega
      · rw [List.filter_cons_of_pos (by simpa using hb)]
        have := ih ((List.mem_cons.1 hl).resolve_left (by rintro rfl; exact hb hD))
        simp only [List.length_cons]; omega
  simpa [del] using this _ hg

/-- One compression step at an unmarked label. -/
theorem step (o : OK X) (ha : u ∈ X.act) (hu : Unmarked X u) :
    ∃ Y h, Red X Y 1 h ∧ OK Y ∧ Y.act.length < X.act.length := by
  have D : ∀ (D : List V) h, u ∈ D → Red X (del X D) 1 h →
      ∃ Y h, Red X Y 1 h ∧ OK Y ∧ Y.act.length < X.act.length := fun D h hD R =>
    ⟨_, h, R, del_ok o D, del_lt ha hD⟩
  -- the general interval `x – u – y`
  have main : ∀ a x s y r, X.lk u a x s → X.lk u (!a) y r → x ≠ y → ¬ Cf X x y → Unmarked X x →
      ∃ Y h, Red X Y 1 h ∧ OK Y ∧ Y.act.length < X.act.length := by
    intro a x s y r L L' xy nc hx
    have ux : u ≠ x := by rintro rfl; exact o.noself L
    have xe : ∀ {t}, t = s ∨ t = !s := by intro t; cases t <;> cases s <;> simp
    rcases Classical.em (∃ w t, X.lk x (!s) w t) with ⟨w, t, l⟩ | no
    · have wu : w ≠ u := by
        rintro rfl
        have l' := o.symm l
        have : t = a ∨ t = !a := by cases t <;> cases a <;> simp
        rcases this with rfl | rfl
        · have := (o.one l' L).2; cases s <;> cases this
        · exact xy (o.one l' L').1
      have wy : w ≠ y := by rintro rfl; exact nc (.inr ⟨_, _, l⟩)
      have H : Sh X x u w y t (!s) a r :=
        ⟨o, hx, hu, o.symm l, by rw [Bool.not_not]; exact o.symm L, L', wy, wu, xy.symm⟩
      exact ⟨_, 0, H.red, H.ok, del_lt (D := [x, u]) ha (by simp)⟩
    · refine D [x, u] 0 (by simp) (del_leaf o hx (o.symm L) ?_)
      intro g t r' l
      rcases xe (t := t) with rfl | rfl
      · exact (o.one l (o.symm L)).1
      · exact (no ⟨_, _, l⟩).elim
  rcases Classical.em (∃ a x s, X.lk u a x s) with ⟨a, x, s, L⟩ | no
  · rcases Classical.em (∃ g t r, X.lk u t g r ∧ g ≠ x) with ⟨y, t, r, L', yx⟩ | al
    · have : t = !a := by
        cases t <;> cases a <;> simp
        · exact yx (o.one L' L).1
        · exact yx (o.one L' L).1
      subst this
      rcases Classical.em (Cf X x y) with c | nc
      · exact D [u, x, y] 1 (by simp) (extract o hu L L' (Ne.symm yx) c)
      rcases o.marked x (o.lk_act' L) with hx | mx
      · exact main a x s y r L L' (Ne.symm yx) nc hx
      rcases o.marked y (o.lk_act' L') with hy | my
      · exact main (!a) y r x s L' (by rw [Bool.not_not]; exact L) yx (fun c => nc (c.symm o)) hy
      have H : Fu X u x y a s r := ⟨o, hu, L, L', Ne.symm yx, nc, mx, my⟩
      exact ⟨_, 0, H.red, H.ok, del_lt (D := [u, y]) ha (by simp)⟩
    · refine D [u, x] 0 (by simp) (del_leaf o hu L ?_)
      intro g t r l
      exact Classical.byContradiction fun n => al ⟨g, t, r, l, n⟩
  · exact D [u] 0 (by simp) (del_isolate o ha hu fun g t r l => no ⟨_, _, _, l⟩)

/-- **Section 3, compression.** Every system reduces to one in which all positions of all groups
are marked. `Red` contains Lemma 4 and the lifting statement for the reduction. -/
theorem reduce : ∀ (n : Nat) (X : St V), OK X → X.act.length ≤ n →
    ∃ Y k h, Red X Y k h ∧ OK Y ∧ ∀ g ∈ Y.act, ¬ Unmarked Y g := by
  intro n
  induction n with
  | zero =>
    intro X o l
    refine ⟨X, 0, 0, Red.refl X, o, fun g hg => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)] at hg; cases hg
  | succ n ih =>
    intro X o l
    rcases Classical.em (∃ u ∈ X.act, Unmarked X u) with ⟨u, ha, hu⟩ | no
    · obtain ⟨Y, h, R, oY, lt⟩ := step o ha hu
      obtain ⟨Z, k', h', R', oZ, m⟩ := ih Y oY (by omega)
      exact ⟨Z, _, _, R.trans R', oZ, m⟩
    · exact ⟨X, 0, 0, Red.refl X, o, fun g hg hu => no ⟨g, hg, hu⟩⟩

end Tuza
