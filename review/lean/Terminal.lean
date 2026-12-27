/-
Section 3 of Five.tex, part 5: once all positions are marked, the groups form a system `Chains`
to which the split lemma, the table rows and the gap-one lemma apply; their cycles are lifted
back to cycles of the chain system with the claimed cost.
-/
import FuseRed
import SplitMain
import RowsMain
import RowsGap
namespace Tuza
universe u
load_dag row14 "dag/row14.json" 1 4 gs25 []

/-- Section 4, "Hence t = 3": packing one and cover at least four is impossible. -/
theorem pack_one_cover {G : Type u} (M : Sys G) (hp : PackLE M 1) (hq : CoverGE M 4) : False := by
  obtain ⟨s, hs, _⟩ := conclude (by decide) row14.root M hp hq
  simp [gs25] at hs

variable {V : Type u} {X : St V}

/-- The valid groups of a compressed system. -/
def toCh (o : OK X) (m : ∀ g ∈ X.act, ¬ Unmarked X g) : Chains {g // g ∈ X.act} where
  len g := X.len g
  at_ g := X.at_ g
  lk g s h r := X.lk g s h r
  pos_le {g _ _} := o.pos_le g.2
  marked g := (o.marked g g.2).resolve_left (m g g.2)
  symm := o.symm
  noself := o.noself
  one h h' := ⟨Subtype.ext (o.one h h').1, (o.one h h').2⟩
  deg2 {g _ _ _} n a b l r := o.deg2 g.2 n a b (l.imp id fun ⟨h, t, k⟩ => ⟨h, t, k⟩)
    (r.imp id fun ⟨h, t, k⟩ => ⟨h, t, k⟩)
  deg3 {g _ _ _ _} n n' n'' a b c l := o.deg3 g.2 n n' n'' a b c
    (l.imp (·.imp id fun ⟨h, t, k⟩ => ⟨h, t, k⟩) (·.imp id fun ⟨h, t, k⟩ => ⟨h, t, k⟩))
  host2 {g h _ _ _ _} n a b c d := Subtype.ext (o.host2 g.2 h.2 n a b c d)
  host3 {g h k _ _ _ _ _ _} n n' n'' a b c d e f p q r := o.host3 g.2 h.2 k.2 n n' n'' a b c d e f
    (fun e => p (Subtype.ext e)) (fun e => q (Subtype.ext e)) (fun e => r (Subtype.ext e))

theorem toCh_pack (o : OK X) (m) {a} (h : ∀ I, Ind X I → I.length ≤ a) : PackLE (toCh o m).toSys a := by
  intro l nd pw
  have := h (l.map (·.1)) ⟨?_, ?_, ?_⟩
  · simpa using this
  · exact List.pairwise_map.2 (nd.imp fun n e => n (Subtype.ext e))
  · intro g hg; obtain ⟨g, _, rfl⟩ := List.mem_map.1 hg; exact g.2
  · refine List.pairwise_map.2 (pw.imp ?_)
    intro x y n c
    refine n (c.imp ?_ id)
    rintro ⟨c, p, q, e, e'⟩
    exact ⟨c, by simp [Chains.toSys, toCh, e], by simp [Chains.toSys, toCh, e']⟩

theorem choose_list {α β : Type _} {P : α → β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, P a b) →
    ∃ m : List β, m.length = l.length ∧ (∀ b ∈ m, ∃ a ∈ l, P a b) ∧ ∀ a ∈ l, ∃ b ∈ m, P a b := by
  intro l
  induction l with
  | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
  | cons a l ih =>
    intro h
    obtain ⟨m, e, h1, h2⟩ := ih fun a ha => h a (by simp [ha])
    obtain ⟨b, hb⟩ := h a (by simp)
    refine ⟨b :: m, by simp [e], ?_, ?_⟩
    · intro b' hb'
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, by simp, hb⟩
      · obtain ⟨a', ha, p⟩ := h1 b' hb'; exact ⟨a', by simp [ha], p⟩
    · intro a' ha'
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, by simp, hb⟩
      · obtain ⟨b', hb, p⟩ := h2 a' ha'; exact ⟨b', by simp [hb], p⟩

theorem toCh_cover (o : OK X) (m) {b} (h : ∀ Q, Cvr X Q → b ≤ Q.length) : CoverGE (toCh o m).toSys b := by
  intro rs val cov
  obtain ⟨Q, e, h1, h2⟩ := choose_list (l := rs)
    (P := fun r (q : Rs V) => q.Valid X ∧ ∀ g : {g // g ∈ X.act}, r.Covers (toCh o m).toSys g → q.Cov X g) (by
    intro r hr
    have := val r hr
    cases r with
    | col c =>
      refine ⟨.col c, trivial, fun g h => ?_⟩
      exact Option.isSome_iff_exists.1 h
    | link x y =>
      obtain ⟨s, t, l⟩ := this
      exact ⟨.lk x s y t, l, fun g h => h.imp (congrArg _) (congrArg _)⟩
    | one x => exact ⟨.one x, trivial, fun g h => congrArg _ h⟩)
  rw [← e]
  refine h Q ⟨fun q hq => ?_, fun g hg => ?_⟩
  · obtain ⟨_, _, v, _⟩ := h1 q hq; exact v
  · obtain ⟨r, hr, c⟩ := cov ⟨g, hg⟩
    obtain ⟨q, hq, _, k⟩ := h2 r hr
    exact ⟨q, hq, k _ c⟩

/-! ### Cost of a solution -/

theorem nodup_len {α : Type _} {l : List α} (nd : l.Nodup) : ∀ {m : List α}, (∀ a ∈ l, a ∈ m) →
    l.length ≤ m.length := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    intro m h
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 nd
    have := ih n2 (m := m.erase a) fun b hb =>
      (List.mem_erase_of_ne (by rintro rfl; exact n1 hb)).2 (h b (by simp [hb]))
    have ha := h a (by simp)
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

/-- The even intervals traversed by a visit. -/
def gl (e : Arc V) : List (V × Nat) := (List.range (gp e)).map fun i => (e.g, min e.p e.q + i)

theorem mem_gl {e : Arc V} {m : V × Nat} : m ∈ gl e ↔ m.1 = e.g ∧ min e.p e.q ≤ m.2 ∧ m.2 < max e.p e.q := by
  obtain ⟨g, i⟩ := m
  simp only [gl, gp, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, a, b⟩; exact ⟨i - min e.p e.q, by omega, rfl, by omega⟩

theorem Sol.gaps {X : St V} (o : OK X) {Cs} (S : Sol X Cs) (U : List (V × Nat)) (nd : U.Nodup)
    (hU : ∀ m ∈ U, m.1 ∈ X.act ∧ m.2 < X.len m.1 ∧ ∀ e ∈ Cs.flatten, m ∉ gl e) :
    (Cs.flatten.map gp).sum + U.length ≤ base X := by
  have h : (U ++ Cs.flatten.flatMap gl).Nodup := by
    refine List.nodup_append.2 ⟨nd, nodup_flatMap.2 ⟨fun e _ => ?_, S.pw.imp ?_⟩, ?_⟩
    · refine List.pairwise_map.2 (List.nodup_range.imp ?_)
      intro a b h e; exact h (by simpa using e)
    · intro a b dj m h1 h2
      have h1 := mem_gl.1 h1; have h2 := mem_gl.1 h2
      exact dj m (mem_vm.2 ⟨h1.1, h1.2.1, by omega⟩) (mem_vm.2 ⟨h2.1, h2.2.1, by omega⟩)
    · rintro m h1 n h2 rfl
      obtain ⟨e, he, h2⟩ := List.mem_flatMap.1 h2
      exact (hU m h1).2.2 e he h2
  have := nodup_len h (m := X.act.flatMap fun g => (List.range (X.len g)).map fun i => (g, i)) (by
    intro m hm
    have : m.1 ∈ X.act ∧ m.2 < X.len m.1 := by
      rcases List.mem_append.1 hm with hm | hm
      · exact ⟨(hU m hm).1, (hU m hm).2.1⟩
      · obtain ⟨e, he, hm⟩ := List.mem_flatMap.1 hm
        obtain ⟨a1, a2, a3⟩ := S.act o he
        obtain ⟨b1, b2, b3⟩ := mem_gl.1 hm
        rw [b1]; exact ⟨a1, by omega⟩
    exact List.mem_flatMap.2 ⟨m.1, this.1, List.mem_map.2 ⟨m.2, by simpa using this.2, rfl⟩⟩)
  have e1 : (Cs.flatten.flatMap gl).length = (Cs.flatten.map gp).sum := by
    rw [List.length_flatMap]; congr 1; exact List.map_congr_left fun e _ => by simp [gl]
  simp only [List.length_append, e1, List.length_flatMap, List.length_map, List.length_range] at this
  rw [Nat.add_comm]; exact this

theorem cost_eq (Cs : List (List (Arc V))) :
    cost Cs = (Cs.flatten.map gp).sum + (Cs.map fun C => C.length / 2).sum := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
    simp only [cost, List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append_nat, cst] at ih ⊢
    omega

/-! ### Lifting witnessed cycles of groups -/

theorem run_range {α : Type _} {R : α → α → Prop} (A : Nat → α) : ∀ n m,
    (∀ i, m ≤ i → i < m + n → R (A i) (A (i+1))) → Run R (A m) ((List.range' (m+1) n).map A) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro m h
    rw [List.range'_succ, List.map_cons]
    exact ⟨h m (Nat.le_refl _) (by omega), ih (m+1) fun i a b => h i (by omega) (by omega)⟩

theorem lst_range {α : Type _} (A : Nat → α) (d : α) : ∀ n m, lst d ((List.range' m (n+1)).map A) = A (m+n) := by
  intro n
  induction n generalizing d with
  | zero => intro m; rfl
  | succ n ih =>
    intro m
    rw [List.range'_succ, List.map_cons]
    show lst (A m) _ = _
    rw [ih]; congr 1; omega

/-- A witnessed cycle of groups lifts to a cycle visiting exactly those groups, once each. -/
theorem lift_cycle (o : OK X) (m) {k} (odd : k % 2 = 1) {x : Nat → {g // g ∈ X.act}}
    (h : WCycle (toCh o m).toSys k x) :
    ∃ C : List (Arc V), Cyc X C ∧ C.length = k ∧ C.map (·.g) = (List.range k).map fun i => (x i).1 := by
  obtain ⟨h3, inj, w, hw⟩ := h
  have ex : ∀ i, ∃ f : Wt V × Nat × Nat, i < k → Stp X f.1 (x i) f.2.1 (x ((i+1) % k)) f.2.2 ∧
      ((∃ c, w i = some c ∧ f.1 = .col c) ∨ ∃ s h r, f.1 = .lk s h r) := by
    intro i
    rcases Classical.em (i < k) with hi | hi
    · have := (hw i hi).1
      cases e : w i with
      | some c =>
        rw [e] at this
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 this.1
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 this.2
        exact ⟨⟨.col c, p, q⟩, fun _ => ⟨⟨(x i).2, (x _).2, hp, hq⟩, .inl ⟨c, rfl, rfl⟩⟩⟩
      | none =>
        rw [e] at this
        obtain ⟨s, r, l⟩ := this
        exact ⟨⟨.lk s (x ((i+1) % k)) r, _, _⟩, fun _ => ⟨⟨rfl, l, rfl, rfl⟩, .inr ⟨_, _, _, rfl⟩⟩⟩
    · exact ⟨⟨.col 0, 0, 0⟩, fun h => (hi h).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice ex
  let A : Nat → Arc V := fun i => ⟨x i, (f (if i = 0 then k - 1 else i - 1)).2.2, (f i).2.1, (f i).1⟩
  have key : ∀ i j, i < k → j = (i+1) % k → Rel X (A i) (A j) := by
    intro i j hi hj
    have jk : j < k := by rw [hj]; exact Nat.mod_lt _ (by omega)
    have cs : (i + 1 < k ∧ j = i + 1) ∨ (i = k - 1 ∧ j = 0) := by
      rcases Classical.em (i + 1 < k) with h | h
      · exact .inl ⟨h, by rw [hj, Nat.mod_eq_of_lt h]⟩
      · right; have : i + 1 = k := by omega
        exact ⟨by omega, by rw [hj, this, Nat.mod_self]⟩
    have pj : (if j = 0 then k - 1 else j - 1) = i := by split <;> omega
    obtain ⟨st, ci⟩ := hf i hi
    obtain ⟨st', cj⟩ := hf j jk
    rw [← hj] at st
    refine ⟨by simp only [A]; rw [pj]; exact st, ?_⟩
    simp only [A]
    rintro (⟨c, e, e'⟩ | ⟨s, h, r, h', t, e, e'⟩)
    · rcases ci with ⟨c1, w1, f1⟩ | ⟨_, _, _, f1⟩
      · rcases cj with ⟨c2, w2, f2⟩ | ⟨_, _, _, f2⟩
        · have := (hw i hi).2
          rw [← hj, w1, w2] at this
          rw [f1] at e; rw [f2] at e'; cases e; cases e'
          simp [Compat] at this
        · rw [f2] at e'; cases e'
      · rw [f1] at e; cases e
    · rw [e] at st; rw [e'] at st'
      have e1 := (o.one (o.symm st.2.1) st'.2.1).1
      have e2 := inj i ((j+1) % k) hi (Nat.mod_lt _ (by omega)) (Subtype.ext e1)
      rcases cs with ⟨_, h⟩ | ⟨_, h⟩
      · rcases Classical.em (j + 1 < k) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at e2; omega
        · rw [show j + 1 = k by omega, Nat.mod_self] at e2; omega
      · rw [h, Nat.mod_eq_of_lt (by omega)] at e2; omega
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  refine ⟨(List.range (n+1)).map A, ⟨by simpa using h3, by simpa using odd, fun d => ?_⟩, by simp, by simp [A]⟩
  have lt := lst_range A d n 0
  rw [List.range_eq_range', lt, List.range'_succ]
  refine ⟨key _ 0 (by omega) (by simp), run_range A n 0 fun i _ hi => key i _ (by omega) ?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]

theorem sol_of_groups {Cs : List (List (Arc V))} (h : ∀ C ∈ Cs, Cyc X C)
    (nd : (Cs.flatten.map (·.g)).Nodup) : Sol X Cs :=
  ⟨h, nodup_flatMap.2 ⟨fun a _ => vm_nodup a, (List.pairwise_map.1 nd).imp fun n => dj_of_ne n⟩⟩

theorem range_nodup {x : Nat → {g // g ∈ X.act}} {k} (inj : ∀ i j, i < k → j < k → x i = x j → i = j) :
    ((List.range k).map fun i => (x i).1).Nodup := by
  refine List.pairwise_map.2 (List.nodup_range.imp_of_mem ?_)
  intro i j hi hj n e
  exact n (inj i j (by simpa using hi) (by simpa using hj) (Subtype.ext e))

/-- Two disjoint witnessed cycles of groups. -/
theorem lift_two (o : OK X) (m) {k l} (hk : k % 2 = 1) (hl : l % 2 = 1) {x y : Nat → {g // g ∈ X.act}}
    (h : WCycle (toCh o m).toSys k x) (h' : WCycle (toCh o m).toSys l y)
    (dj : ∀ i j, i < k → j < l → x i ≠ y j) :
    ∃ Cs, Sol X Cs ∧ Cs.length = 2 ∧ cost Cs ≤ k / 2 + l / 2 + base X := by
  obtain ⟨C, c1, c2, c3⟩ := lift_cycle o m hk h
  obtain ⟨D, d1, d2, d3⟩ := lift_cycle o m hl h'
  have S : Sol X [C, D] := by
    refine sol_of_groups (by simp [c1, d1]) ?_
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, c3, d3]
    refine List.nodup_append.2 ⟨range_nodup h.2.1, range_nodup h'.2.1, ?_⟩
    rintro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact dj i j (by simpa using hi) (by simpa using hj) (Subtype.ext e)
  refine ⟨_, S, rfl, ?_⟩
  have := S.gaps o [] .nil (by simp)
  rw [cost_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil] at this ⊢
  omega

/-! ### Lifting the two triangles of the split lemma -/

def Wit.to (w : Wit) (h : V) : Wt V := match w with | .col c => .col c | .lk s r => .lk s h r

theorem stp_to (o : OK X) (m) {w a b p q} (h : StepAt (toCh o m) w a b p q) :
    Stp X (w.to b.1) a.1 p b.1 q := by
  cases w with
  | col c => exact ⟨a.2, b.2, h.1, h.2⟩
  | lk s r => exact ⟨rfl, h.1, h.2.1, h.2.2⟩

theorem nb_to (o : OK X) (m) {v w a b c p q p' q'} (h : StepAt (toCh o m) v a b p q)
    (h' : StepAt (toCh o m) w b c p' q') (n : ¬ SameCol v w) (ac : a ≠ c) :
    ¬ Bad (v.to b.1) (w.to c.1) := by
  rintro (⟨c, e, e'⟩ | ⟨s, k, r, k', t, e, e'⟩)
  · cases v <;> cases w <;> simp only [Wit.to] at e e' <;> cases e <;> cases e'
    exact n ⟨_, rfl, rfl⟩
  · cases v <;> cases w <;> simp only [Wit.to] at e e' <;> cases e <;> cases e'
    exact ac (Subtype.ext (o.one (o.symm h.1) h'.1).1)

def arcs (o : OK X) (m) (T : Lift (toCh o m)) : List (Arc V) :=
  [⟨T.a.1, T.pa, T.qa, T.u.to T.b.1⟩, ⟨T.b.1, T.pb, T.qb, T.v.to T.c.1⟩, ⟨T.c.1, T.pc, T.qc, T.w.to T.a.1⟩]

theorem arcs_cyc (o : OK X) (m) (T : Lift (toCh o m)) : Cyc X (arcs o m T) :=
  ⟨by simp [arcs], by simp [arcs], fun _ =>
    ⟨⟨stp_to o m T.sw, nb_to o m T.sw T.su T.wu T.bc.symm⟩, ⟨stp_to o m T.su, nb_to o m T.su T.sv T.uv T.ac⟩,
      ⟨stp_to o m T.sv, nb_to o m T.sv T.sw T.vw T.ab.symm⟩, trivial⟩⟩

theorem arcs_nodup (o : OK X) (m) (T : Lift (toCh o m)) : ((arcs o m T).flatMap vm).Nodup := by
  refine nodup_flatMap.2 ⟨fun a _ => vm_nodup a, .cons ?_ (.cons ?_ (.cons (by simp) .nil))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl)
    · exact dj_of_ne fun e => T.ab (Subtype.ext e)
    · exact dj_of_ne fun e => T.ac (Subtype.ext e)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b rfl; exact dj_of_ne fun e => T.bc (Subtype.ext e)

theorem arcs_marks (o : OK X) (m) (T : Lift (toCh o m)) {k} (h : k ∈ (arcs o m T).flatMap vm) :
    ∃ g : {g // g ∈ X.act}, g.1 = k.1 ∧ T.marks g k.2 := by
  obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
  have h := mem_vm.1 h
  simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨T.a, h.1.symm, .inl ⟨rfl, h.2⟩⟩
  · exact ⟨T.b, h.1.symm, .inr (.inl ⟨rfl, h.2⟩)⟩
  · exact ⟨T.c, h.1.symm, .inr (.inr ⟨rfl, h.2⟩)⟩

/-- The two lifts of the split lemma cost at most one above the baseline together. -/
theorem lift_split (o : OK X) (m) (h : Split (toCh o m)) :
    ∃ Cs, Sol X Cs ∧ Cs.length = 2 ∧ cost Cs ≤ 1 + base X := by
  obtain ⟨T, T', dj, g, i, hi, u1, u2⟩ := h
  have S : Sol X [arcs o m T, arcs o m T'] := by
    refine ⟨by simp [arcs_cyc], ?_⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_append]
    refine List.nodup_append.2 ⟨arcs_nodup o m T, arcs_nodup o m T', ?_⟩
    rintro a ha b hb rfl
    obtain ⟨g, e, h⟩ := arcs_marks o m T ha
    obtain ⟨g', e', h'⟩ := arcs_marks o m T' hb
    have : g = g' := Subtype.ext (e.trans e'.symm)
    subst this; exact dj _ _ ⟨h, h'⟩
  have G : ∀ T : Lift (toCh o m), ¬ T.gaps g i → ∀ e ∈ arcs o m T, (g.1, i) ∉ gl e := by
    intro T n e he hg
    have hg := mem_gl.1 hg
    simp only [arcs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact n (.inl ⟨Subtype.ext hg.1, hg.2⟩)
    · exact n (.inr (.inl ⟨Subtype.ext hg.1, hg.2⟩))
    · exact n (.inr (.inr ⟨Subtype.ext hg.1, hg.2⟩))
  refine ⟨_, S, rfl, ?_⟩
  have := S.gaps o [(g.1, i)] (by simp) (by
    intro k hk; rw [List.mem_singleton] at hk; subst hk
    refine ⟨g.2, hi, fun e he => ?_⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at he
    exact he.elim (G T u1 e) (G T' u2 e))
  rw [cost_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, arcs] at this ⊢
  omega

/-! ### The group theorem -/

/-- For marked groups: if packings have at most `a` groups and covers at least `b` resources, there
are `b - a` cycles without common marks of total cost at most `a` above the baseline. -/
theorem groups (o : OK X) (m : ∀ g ∈ X.act, ¬ Unmarked X g) (a b : Nat)
    (hp : ∀ I, Ind X I → I.length ≤ a) (hq : ∀ Q, Cvr X Q → b ≤ Q.length) :
    ∃ Cs, Sol X Cs ∧ b ≤ a + Cs.length ∧ cost Cs ≤ a + base X := by
  have P := toCh_pack o m hp
  have Q := toCh_cover o m hq
  have b5 : b ≤ 5 := by
    refine hq [.col 0, .col 1, .col 2, .col 3, .col 4] ⟨by simp [Rs.Valid], fun g hg => ?_⟩
    obtain ⟨c, h⟩ := ((o.marked g hg).resolve_left (m g hg)) 0 (Nat.zero_le _)
    refine ⟨.col c, ?_, _, h⟩
    have : ∀ c : Fin 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide
    rcases this c with rfl | rfl | rfl | rfl | rfl <;> simp
  have one : ∀ k x, k % 2 = 1 → k ≤ 2*a+1 → b = a + 1 → WCycle (toCh o m).toSys k x →
      ∃ Cs, Sol X Cs ∧ b ≤ a + Cs.length ∧ cost Cs ≤ a + base X := by
    intro k x hk hl hb h
    obtain ⟨C, c1, c2, c3⟩ := lift_cycle o m hk h
    have S : Sol X [C] := sol_of_groups (by simp [c1]) (by simpa [c3] using range_nodup h.2.1)
    refine ⟨_, S, by simp [hb], ?_⟩
    have := S.gaps o [] .nil (by simp)
    rw [cost_eq]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil] at this ⊢
    omega
  rcases Classical.em (b ≤ a) with h | h
  · exact ⟨[], ⟨by simp, by simp⟩, by simpa using h, by simp [cost]⟩
  rcases Classical.em (a = 0) with rfl | a0
  · have : X.act = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro g hg
      have := hp [g] ⟨by simp, by simpa using hg, by simp⟩
      simp at this
    have := hq [] ⟨by simp, by simp [this]⟩
    simp at this; omega
  rcases Classical.em (b = a + 1) with rfl | h1
  · obtain ⟨k, x, hk, hl, h⟩ := gap_one (toCh o m).toSys a (by omega) (by omega) P Q
    exact one k x hk hl rfl h
  have Q' : ∀ c, c ≤ b → CoverGE (toCh o m).toSys c := fun c hc rs h h' => Nat.le_trans hc (Q rs h h')
  have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha with rfl | rfl | rfl
  · rcases Classical.em (b = 3) with rfl | b3
    · obtain ⟨Cs, S, l, c⟩ := lift_split o m (split_lemma (toCh o m) P Q)
      exact ⟨Cs, S, by omega, c⟩
    · exact (pack_one_cover _ P (Q' 4 (by omega))).elim
  · rcases Classical.em (b = 4) with rfl | b4
    · obtain ⟨x, y, h, h', dj⟩ := table_row1 _ P Q
      obtain ⟨Cs, S, l, c⟩ := lift_two o m (by decide) (by decide) h h' dj
      exact ⟨Cs, S, by omega, c⟩
    · exact (table_row2 _ P (Q' 5 (by omega))).elim
  · have : b = 5 := by omega
    subst this
    rcases table_row3 _ P Q with ⟨x, y, h, h', dj⟩ | ⟨x, y, h, h', dj⟩
    · obtain ⟨Cs, S, l, c⟩ := lift_two o m (by decide) (by decide) h h' dj
      exact ⟨Cs, S, by omega, by omega⟩
    · obtain ⟨Cs, S, l, c⟩ := lift_two o m (by decide) (by decide) h h' dj
      exact ⟨Cs, S, by omega, by omega⟩

/-- The same statement for every system, by compression, Lemma 4 and lifting. The baseline of an
uncompressed system is zero, so there the total cost is at most the packing number. -/
theorem transfer (o : OK X) (a b : Nat) (hp : ∀ I, Ind X I → I.length ≤ a)
    (hq : ∀ Q, Cvr X Q → b ≤ Q.length) :
    ∃ Cs, Sol X Cs ∧ b ≤ a + Cs.length ∧ cost Cs ≤ a + base X := by
  obtain ⟨Y, k, h, R, oY, mY⟩ := reduce _ X o (Nat.le_refl _)
  have ka : k ≤ a := by
    obtain ⟨J, hJ, e⟩ := R.pack [] ⟨by simp, by simp, by simp⟩
    have := hp J hJ; simp at e; omega
  obtain ⟨Cs, S, l, c⟩ := groups oY mY (a - k) (b - k - h) (fun I hI => by
      obtain ⟨J, hJ, e⟩ := R.pack I hI
      have := hp J hJ; omega) (fun Q hQ => by
      obtain ⟨Q', hQ', e⟩ := R.cover Q hQ
      have := hq Q' hQ'; omega)
  obtain ⟨Cs', S', l', c'⟩ := R.lift Cs S
  exact ⟨Cs', S', by omega, by omega⟩

end Tuza
#print axioms Tuza.transfer
