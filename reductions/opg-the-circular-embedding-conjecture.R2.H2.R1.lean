import OMAReductions.R_opg_the_circular_embedding_conjecture_R2

-- Credit: @Qwert-ly

/-!
# Splitting a face through the neighbors of a maximum-degree vertex

Cut the distinguished face at the terminals. Each arc takes the color of
its final terminal. At a cut, parity forces the two arc colors into the
same component of the link. In the remaining cases we distinguish whether
any other vertex needs a link test.
-/

namespace OMA.R_opg_the_circular_embedding_conjecture_R2_H2_R1

open OMA.S_opg_the_circular_embedding_conjecture SimpleGraph Set

-- Only the cyclic terminal paths and the double cover are needed in this case.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    3 ≤ S.ncard → (∀ x y, G.Adj x y → x ∈ S) →
    (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ a : V, 4 ≤ (G.neighborSet a).ncard → (∀ v, (G.neighborSet v).ncard ≤ (G.neighborSet a).ncard) →
    (∃ x ∈ S, x ≠ a ∧ (¬G.Adj a x ∨ 4 ≤ (G.neighborSet x).ncard)) →
    (∀ v ∈ S, HasCircularEmbedding (G.deleteIncidenceSet v)) →
    (¬ ∃ (k : ℕ) (face : Fin k → Σ u : V, (G.deleteIncidenceSet a).Walk u u),
      (∀ i, (face i).2.IsCycle) ∧
      (∀ e ∈ (G.deleteIncidenceSet a).edgeSet, {i | e ∈ (face i).2.edges}.ncard = 2) ∧
      (∀ v : V, ∀ e ∈ (G.deleteIncidenceSet a).edgeSet,
        ∀ d ∈ (G.deleteIncidenceSet a).edgeSet, v ∈ e → v ∈ d →
          Relation.ReflTransGen (CornerAdj face v) e d) ∧
      ∃ i, ∀ v, G.Adj a v → v ∈ (face i).2.support) →
    (∀ v, v ≠ a → (G.neighborSet v).ncard ≤ 3) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C) (f : V → C) (σ : Equiv.Perm V),
    σ.IsCycle ∧ (∀ x, σ x ≠ x ↔ G.Adj a x) ∧ InjOn f (G.neighborSet a) ∧
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → (G.deleteIncidenceSet a).Adj x y) ∧
    (∀ x y, (G.deleteIncidenceSet a).Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.ncard ≤ 2 ∧
      ({x | i ∈ F v x}.ncard = 1 ↔ G.Adj a v ∧ (i = f v ∨ i = f (σ v))))

-- A second vertex of degree at least four may require a link test.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (S : Set V) (G : SimpleGraph V),
    3 ≤ S.ncard → (∀ x y, G.Adj x y → x ∈ S) →
    (∀ a b (P : V → Prop),
      (∀ x y, G.Adj x y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
      ∀ x ∈ S, ∀ y ∈ S, x ≠ a → x ≠ b → y ≠ a → y ≠ b → (P x ↔ P y)) →
    ∀ a : V, 4 ≤ (G.neighborSet a).ncard → (∀ v, (G.neighborSet v).ncard ≤ (G.neighborSet a).ncard) →
    (∃ x ∈ S, x ≠ a ∧ (¬G.Adj a x ∨ 4 ≤ (G.neighborSet x).ncard)) →
    (∀ v ∈ S, HasCircularEmbedding (G.deleteIncidenceSet v)) →
    (¬ ∃ (k : ℕ) (face : Fin k → Σ u : V, (G.deleteIncidenceSet a).Walk u u),
      (∀ i, (face i).2.IsCycle) ∧
      (∀ e ∈ (G.deleteIncidenceSet a).edgeSet, {i | e ∈ (face i).2.edges}.ncard = 2) ∧
      (∀ v : V, ∀ e ∈ (G.deleteIncidenceSet a).edgeSet,
        ∀ d ∈ (G.deleteIncidenceSet a).edgeSet, v ∈ e → v ∈ d →
          Relation.ReflTransGen (CornerAdj face v) e d) ∧
      ∃ i, ∀ v, G.Adj a v → v ∈ (face i).2.support) →
    (∃ v, v ≠ a ∧ 4 ≤ (G.neighborSet v).ncard) →
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C) (f : V → C) (σ : Equiv.Perm V),
    σ.IsCycle ∧ (∀ x, σ x ≠ x ↔ G.Adj a x) ∧ InjOn f (G.neighborSet a) ∧
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → (G.deleteIncidenceSet a).Adj x y) ∧
    (∀ x y, (G.deleteIncidenceSet a).Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.ncard ≤ 2 ∧
      ({x | i ∈ F v x}.ncard = 1 ↔ G.Adj a v ∧ (i = f v ∨ i = f (σ v)))) ∧
    (∀ v, v ≠ a → 4 ≤ (G.neighborSet v).ncard → ∀ P : C → Prop,
      (∀ x, ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j)

-- In a union of components of the link every edge contributes zero or two
-- incidences. Of the two colors occurring just once, it must contain both or neither.
section Helpers

private lemma parity {V C : Type} [Fintype V] [Fintype C] (B : V → Set C)
    (pairs : ∀ x, (B x).ncard = 0 ∨ (B x).ncard = 2)
    (i j : C) (hi : {x | i ∈ B x}.ncard = 1)
    (rest : ∀ c, c ≠ i → c ≠ j → {x | c ∈ B x}.ncard = 0 ∨ {x | c ∈ B x}.ncard = 2)
    (P : C → Prop) (cl : ∀ x, ∀ c ∈ B x, ∀ d ∈ B x, P c → P d) (hp : P i) : P j := by
  classical
  by_contra hn
  let w (x : V) (c : C) : ℕ := if c ∈ B x ∧ P c then 1 else 0
  have count {α : Type} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
      (∑ x : α, if x ∈ s then (1 : ℕ) else 0) = s.ncard := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Set.ncard_coe_finset]
    congr 1
    ext
    simp
  have sumEven {α : Type} (s : Finset α) (f : α → ℕ) (h : ∀ x ∈ s, Even (f x)) :
      Even (∑ x ∈ s, f x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact (h x (Finset.mem_insert_self _ _)).add
        (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
  have row (x : V) : Even (∑ c, w x c) := by
    by_cases h : ∃ c ∈ B x, P c
    · obtain ⟨c, hc, hpc⟩ := h
      have he (d : C) : (d ∈ B x ∧ P d) ↔ d ∈ B x :=
        ⟨And.left, fun hd => ⟨hd, cl x c hc d hd hpc⟩⟩
      simp only [w, he]
      rw [count]
      rcases pairs x with e | e <;> rw [e] <;> decide
    · have he (c : C) : ¬(c ∈ B x ∧ P c) := fun h' => h ⟨c, h'⟩
      simp [w, he]
  have col (c : C) : (∑ x, w x c) = if P c then {x | c ∈ B x}.ncard else 0 := by
    by_cases h : P c
    · simp only [w, h, and_true, if_true]
      exact count {x | c ∈ B x}
    · simp [w, h]
  have e : Even (∑ x, ∑ c, w x c) := sumEven _ _ fun x _ => row x
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), col i, if_pos hp, hi] at e
  have r : Even (∑ c ∈ Finset.univ.erase i, ∑ x, w x c) := by
    apply sumEven
    intro c hc
    rw [col]
    split_ifs with pc
    · rcases rest c (Finset.mem_erase.mp hc).1 (fun eq => hn (eq ▸ pc)) with h | h <;>
        rw [h] <;> decide
    · exact ⟨0, rfl⟩
  obtain ⟨m, hm⟩ := e
  obtain ⟨n, hn'⟩ := r
  omega

variable {V : Type} {D : SimpleGraph V}

private lemma cutPath (T : Set V) {u x : V} (hu : u ∈ T) (p : D.Walk x u)
    (hne : ¬p.Nil) (hed : p.edges.Nodup) (hnd : p.support.tail.Nodup) :
    ∃ (σ : Equiv.Perm V) (b : Sym2 V → V),
      (∀ v, v ∉ T ∩ {z | z ∈ p.support.tail} → σ v = v) ∧
      (∀ P : V → Prop, P u → (∀ v, v ∈ T → v ∈ p.support.tail → P v → P (σ v)) →
        ∀ v, v ∈ T → v ∈ p.support.tail → P v) ∧
      (∃ y, s(x,y) ∈ p.edges ∧ b s(x,y) = σ u) ∧
      (∃ y, s(u,y) ∈ p.edges ∧ b s(u,y) = u) ∧
      (∀ v, v ∈ p.support.tail → v ≠ u →
        ∃ y z, y ≠ z ∧ s(v,y) ∈ p.edges ∧ s(v,z) ∈ p.edges ∧
          ((v ∈ T ∧ b s(v,y) = v ∧ b s(v,z) = σ v) ∨
           (v ∉ T ∧ b s(v,y) = b s(v,z)))) := by
  classical
  revert hne hed hnd hu
  induction p with
  | nil => intro _ hne _ _; exact (hne .nil).elim
  | @cons x y u h q ih =>
    intro hu hne hed hnd
    rw [Walk.edges_cons, List.nodup_cons] at hed
    cases q with
    | nil =>
      let root := (fun {v : V} (_ : v ∈ T) => v) hu
      refine ⟨1, fun _ => root, fun _ _ => rfl, ?_, ⟨root, by simp [root], rfl⟩,
        ⟨x, by rw [Sym2.eq_swap]; exact (List.mem_cons.mpr (Or.inl rfl)), rfl⟩, ?_⟩
      · intro P hp _ v _ hv
        simp at hv
        subst v
        exact hp
      · intro v hv hn
        exact (hn (by simpa using hv)).elim
    | cons g r =>
      change (y :: r.support).Nodup at hnd
      rw [List.nodup_cons] at hnd
      let p := Walk.cons g r
      have yn : y ∉ p.support.tail := hnd.1
      have ut : u ∈ p.support.tail := by
        change u ∈ r.support
        exact r.end_mem_support
      obtain ⟨τ, c, fix, reach, ⟨w, hw, cw⟩, ⟨t, ht, ct⟩, corners⟩ :=
        ih hu (by simp) hed.2 hnd.2
      have fy : τ y = y := fix y fun m => yn m.2
      let σ : Equiv.Perm V := if y ∈ T then τ * Equiv.swap u y else τ
      have su : σ u = if y ∈ T then y else τ u := by
        by_cases hy : y ∈ T <;> simp [σ, hy, fy]
      have sy : y ∈ T → σ y = τ u := fun hy => by simp [σ, hy]
      have other (v : V) (vu : v ≠ u) (vy : v ≠ y) : σ v = τ v := by
        by_cases hy : y ∈ T <;> simp [σ, hy, Equiv.swap_apply_of_ne_of_ne vu vy]
      let b := fun e => if e = s(x,y) then σ u else c e
      have old (e) (he : e ∈ p.edges) : b e = c e := by
        by_cases heq : e = s(x,y)
        · subst e
          exact (hed.1 he).elim
        · simp [b, heq]
      have new : b s(y,x) = σ u := by rw [Sym2.eq_swap]; exact if_pos rfl
      refine ⟨σ, b, ?_, ?_, ⟨y, (List.mem_cons.mpr (Or.inl rfl)), if_pos rfl⟩,
        ⟨t, List.mem_cons_of_mem _ ht, (old _ ht).trans ct⟩, ?_⟩
      · intro v hv
        change ¬(v ∈ T ∧ v ∈ y :: p.support.tail) at hv
        have vu : v ≠ u := by
          intro e
          subst v
          exact hv ⟨hu, List.mem_cons_of_mem _ ut⟩
        by_cases vy : v = y
        · subst v
          have hy : y ∉ T := fun h' => hv ⟨h', (List.mem_cons.mpr (Or.inl rfl))⟩
          simpa only [σ, if_neg hy] using fy
        rw [other v vu vy]
        exact fix v fun h' => hv ⟨h'.1, List.mem_cons_of_mem _ h'.2⟩
      · intro P pu step v hv hm
        change v ∈ y :: p.support.tail at hm
        have first := step u hu (List.mem_cons_of_mem _ ut) pu
        rw [su] at first
        have py (hy : y ∈ T) : P y := by simpa only [if_pos hy] using first
        rcases List.mem_cons.mp hm with e | hm
        · subst v
          exact py hv
        refine reach P pu ?_ v hv hm
        intro d hd md pd
        by_cases du : d = u
        · subst d
          by_cases hy : y ∈ T
          · rw [← sy hy]
            exact step y hy (List.mem_cons.mpr (Or.inl rfl)) (py hy)
          rwa [if_neg hy] at first
        have dvy : d ≠ y := by
          intro e
          subst d
          exact yn md
        rw [← other d du dvy]
        exact step d hd (List.mem_cons_of_mem y md) pd
      · intro v hv vu
        change v ∈ y :: p.support.tail at hv
        rcases List.mem_cons.mp hv with e | hv
        · subst v
          have xw : x ≠ w := by
            intro e
            subst w
            exact hed.1 (by rw [Sym2.eq_swap]; exact hw)
          refine ⟨x, w, xw, ?_, List.mem_cons_of_mem _ hw, ?_⟩
          · rw [Sym2.eq_swap]
            exact (List.mem_cons.mpr (Or.inl rfl))
          rw [new, old _ hw, cw]
          by_cases hy : y ∈ T
          · exact Or.inl ⟨hy, su.trans (if_pos hy), (sy hy).symm⟩
          exact Or.inr ⟨hy, su.trans (if_neg hy)⟩
        obtain ⟨l, m, ne, hl, hm, e⟩ := corners v hv vu
        refine ⟨l, m, ne, List.mem_cons_of_mem _ hl, List.mem_cons_of_mem _ hm, ?_⟩
        rw [old _ hl, old _ hm, other v vu (fun eq => yn (eq ▸ hv))]
        exact e

private lemma arcLabels [Fintype V] (T : Set V) (many : 4 ≤ T.ncard)
    {r : V} (p : D.Walk r r) (hc : p.IsCycle)
    (hits : ∀ v ∈ T, v ∈ p.support) :
    ∃ (σ : Equiv.Perm V) (b : Sym2 V → V), σ.IsCycle ∧ (∀ v, σ v ≠ v ↔ v ∈ T) ∧
      ∀ v, {y | s(v,y) ∈ p.edges}.Nonempty →
        ∃ y z, y ≠ z ∧ s(v,y) ∈ p.edges ∧ s(v,z) ∈ p.edges ∧
          ((v ∈ T ∧ b s(v,y) = v ∧ b s(v,z) = σ v) ∨
           (v ∉ T ∧ b s(v,y) = b s(v,z))) := by
  classical
  obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (show T.ncard ≠ 0 by omega)
  have hm := hits u hu
  let l := p.takeUntil u hm
  let d := p.dropUntil u hm
  have eq : l.append d = p := p.take_spec hm
  let q := d.append l
  have tails {x y z : V} (a : D.Walk x y) (b : D.Walk y z) :
      (a.append b).support.tail = a.support.tail ++ b.support.tail := by
    rw [Walk.support_append]
    cases a <;> rfl
  have ts : q.support.tail.Perm p.support.tail := by
    rw [← eq, show q = d.append l from rfl, tails, tails]
    exact List.perm_append_comm
  have es : q.edges.Perm p.edges := by
    rw [← eq, show q = d.append l from rfl, Walk.edges_append, Walk.edges_append]
    exact List.perm_append_comm
  have tail (v : V) (hv : v ∈ p.support) : v ∈ q.support.tail := by
    apply ts.mem_iff.mpr
    have nonempty : ∀ {x y : V} (a : D.Walk x y), ¬a.Nil →
        v ∈ a.support → v ≠ x ∨ v = y → v ∈ a.support.tail := by
      intro x y a hn h h'
      cases a with
      | nil => exact (hn .nil).elim
      | cons _ w =>
        rcases h' with ne | rfl
        · exact (List.mem_cons.mp h).resolve_left ne
        exact w.end_mem_support
    exact nonempty p hc.not_nil hv (ne_or_eq _ _)
  have nq : ¬q.Nil := by
    have h := tail u hm
    intro hn
    have empty : ∀ {x y : V} (w : D.Walk x y), w.Nil → w.support.tail = [] := by
      rintro _ _ _ ⟨⟩
      rfl
    rw [empty q hn] at h
    exact List.not_mem_nil h
  obtain ⟨σ, b, fix, reach, ⟨z, hz, bz⟩, ⟨y, hy, by'⟩, corners⟩ :=
    cutPath T hu q nq (es.nodup_iff.mpr hc.edges_nodup) (ts.nodup_iff.mpr hc.support_nodup)
  have all (P : V → Prop) (h : P u) (step : ∀ v ∈ T, P v → P (σ v)) :
      ∀ v ∈ T, P v :=
    fun v hv => reach P h (fun w hw _ => step w hw) v hv (tail v (hits v hv))
  have moved : σ u ≠ u := by
    intro he
    have sub : T ⊆ {u} := fun v hv =>
      all (· = u) rfl (by intro w _ e; rw [e, he]) v hv
    have bound := Set.ncard_le_ncard sub
    rw [Set.ncard_singleton] at bound
    omega
  have supp (v : V) : σ v ≠ v ↔ v ∈ T := by
    refine ⟨fun h => Classical.byContradiction fun hv => h (fix v fun m => hv m.1), ?_⟩
    intro hv e
    have ne : u ≠ v := fun h => moved (by rw [h, e])
    exact all (· ≠ v) ne (fun w _ hw ew => hw (σ.injective (ew.trans e.symm))) v hv rfl
  refine ⟨σ, b, ⟨u, moved, ?_⟩, supp, ?_⟩
  · intro v hv
    refine all (fun w => ∃ n : ℤ, (σ ^ n) u = w) ⟨0, by simp⟩ ?_ v ((supp v).mp hv)
    rintro w _ ⟨n, rfl⟩
    exact ⟨1 + n, by simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩
  intro v hv
  by_cases e : v = u
  · subst v
    have ne : y ≠ z := fun he => moved (bz.symm.trans (he ▸ by'))
    exact ⟨y, z, ne, es.mem_iff.mp hy, es.mem_iff.mp hz, Or.inl ⟨hu, by', bz⟩⟩
  obtain ⟨w, hw⟩ := hv
  have mem := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mpr
    ⟨s(v,w), hw, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  obtain ⟨i, j, ne, hi, hj, h⟩ := corners v (tail v mem) e
  exact ⟨i, j, ne, es.mem_iff.mp hi, es.mem_iff.mp hj, h⟩

private lemma two {x : V} (p : D.Walk x x) (h : p.IsCycle) (v : V)
    (hv : {y | s(v,y) ∈ p.edges}.Nonempty) :
    {y | s(v,y) ∈ p.edges}.ncard = 2 := by
  have eq : {y | s(v,y) ∈ p.edges} = p.toSubgraph.spanningCoe.neighborSet v := by
    ext y
    change s(v,y) ∈ p.edges ↔ p.toSubgraph.Adj v y
    rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
  rw [eq] at hv ⊢
  exact h.isCycles_spanningCoe_toSubgraph hv

private lemma arcDegree [Fintype V] (T : Set V) (σ : Equiv.Perm V)
    (moved : ∀ v, σ v ≠ v ↔ v ∈ T) (b : Sym2 V → V)
    {u : V} (p : D.Walk u u) (hc : p.IsCycle) (hits : ∀ v ∈ T, v ∈ p.support)
    (corners : ∀ v, {y | s(v,y) ∈ p.edges}.Nonempty →
      ∃ y z, y ≠ z ∧ s(v,y) ∈ p.edges ∧ s(v,z) ∈ p.edges ∧
        ((v ∈ T ∧ b s(v,y) = v ∧ b s(v,z) = σ v) ∨
         (v ∉ T ∧ b s(v,y) = b s(v,z)))) (v i : V) :
    let A := {x | s(v,x) ∈ p.edges ∧ b s(v,x) = i}
    A.ncard ≤ 2 ∧ (A.ncard = 1 ↔ v ∈ T ∧ (i = v ∨ i = σ v)) := by
  classical
  let E := {x | s(v,x) ∈ p.edges}
  let A := {x | s(v,x) ∈ p.edges ∧ b s(v,x) = i}
  change A.ncard ≤ 2 ∧ (A.ncard = 1 ↔ _)
  have sub : A ⊆ E := fun _ h => h.1
  by_cases he : E.Nonempty
  · have card := two p hc v he
    refine ⟨(ncard_le_ncard sub).trans card.le, ?_⟩
    obtain ⟨y, z, ne, hy, hz, h⟩ := corners v he
    have pair : ({y,z} : Set V) = E := by
      refine eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro x (rfl | rfl)
        · exact hy
        · exact hz
      · rw [ncard_pair ne]
        exact card.le
    have mem (x : V) : x ∈ A ↔ (x = y ∧ b s(v,y) = i) ∨ (x = z ∧ b s(v,z) = i) := by
      change x ∈ E ∧ b s(v,x) = i ↔ _
      rw [← pair, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, e⟩
        · exact Or.inl ⟨rfl, e⟩
        · exact Or.inr ⟨rfl, e⟩
      · rintro (⟨rfl, e⟩ | ⟨rfl, e⟩)
        · exact ⟨Or.inl rfl, e⟩
        · exact ⟨Or.inr rfl, e⟩
    rcases h with ⟨hv, by', bz⟩ | ⟨hv, eq⟩
    · have nv := (moved v).mpr hv
      by_cases hi : i = v
      · subst i
        have hA : A = {y} := by ext x; simp [mem, by', bz, nv]
        simp [hA, hv]
      by_cases hj : i = σ v
      · subst i
        have hA : A = {z} := by ext x; simp [mem, by', bz, Ne.symm nv]
        simp [hA, hv]
      have hA : A = ∅ := by ext x; simp [mem, by', bz, Ne.symm hi, Ne.symm hj]
      simp [hA, hi, hj]
    · by_cases hi : b s(v,z) = i
      · have hA : A = {y,z} := by ext x; simp [mem, eq, hi]
        simp [hA, ncard_pair ne, hv]
      have hA : A = ∅ := by ext x; simp [mem, eq, hi]
      simp [hA, hv]
  have hn : v ∉ T := by
    intro hv
    obtain ⟨e, h, h'⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).mp
      (hits v hv)
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp h'
    exact he ⟨w, h⟩
  have hA : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => he ⟨x, sub hx⟩
  simp [hA, hn]

private lemma splitFace [Fintype V] (G : SimpleGraph V) (a : V)
    (many : 4 ≤ (G.neighborSet a).ncard) {k : ℕ}
    (face : Fin k → Σ u : V, (G.deleteIncidenceSet a).Walk u u)
    (cyc : ∀ i, (face i).2.IsCycle)
    (cov : ∀ e ∈ (G.deleteIncidenceSet a).edgeSet, {i | e ∈ (face i).2.edges}.ncard = 2)
    (link : ∀ v : V, ∀ e ∈ (G.deleteIncidenceSet a).edgeSet,
      ∀ d ∈ (G.deleteIncidenceSet a).edgeSet, v ∈ e → v ∈ d →
        Relation.ReflTransGen (CornerAdj face v) e d)
    (t : Fin k) (hits : ∀ v, G.Adj a v → v ∈ (face t).2.support) :
    ∃ (C : Type) (_ : Finite C) (F : V → V → Set C) (f : V → C) (σ : Equiv.Perm V),
    σ.IsCycle ∧ (∀ x, σ x ≠ x ↔ G.Adj a x) ∧ InjOn f (G.neighborSet a) ∧
    (∀ x y, F x y = F y x) ∧
    (∀ x y i, i ∈ F x y → (G.deleteIncidenceSet a).Adj x y) ∧
    (∀ x y, (G.deleteIncidenceSet a).Adj x y → (F x y).ncard = 2) ∧
    (∀ v i, {x | i ∈ F v x}.ncard ≤ 2 ∧
      ({x | i ∈ F v x}.ncard = 1 ↔ G.Adj a v ∧ (i = f v ∨ i = f (σ v)))) ∧
    (∀ v, v ≠ a → 4 ≤ (G.neighborSet v).ncard → ∀ P : C → Prop,
      (∀ x, ∀ i ∈ F v x, ∀ j ∈ F v x, P i → P j) →
      ∀ x y, ∀ i ∈ F v x, ∀ j ∈ F v y, P i → P j) := by
  classical
  obtain ⟨σ, b, cycle, moved, corners⟩ :=
    arcLabels (G.neighborSet a) many (face t).2 (cyc t) hits
  let label (e : Sym2 V) (i : Fin k) : Fin k ⊕ V :=
    if i = t then Sum.inr (b e) else Sum.inl i
  let B (e : Sym2 V) := label e '' {i | e ∈ (face i).2.edges}
  let F (v x : V) := B s(v,x)
  have adj (v x : V) (c) (h : c ∈ F v x) : (G.deleteIncidenceSet a).Adj v x := by
    obtain ⟨i, hi, _⟩ := h
    exact (face i).2.edges_subset_edgeSet hi
  have size (v x : V) (h : (G.deleteIncidenceSet a).Adj v x) : (F v x).ncard = 2 := by
    have inj : Function.Injective (label s(v,x)) := by
      intro i j
      unfold label
      by_cases hi : i = t
      · subst i
        by_cases hj : j = t
        · exact fun _ => hj.symm
        simp [hj]
      by_cases hj : j = t
      · subst j
        simp [hi]
      simp [hi, hj]
    change (label s(v,x) '' {i | s(v,x) ∈ (face i).2.edges}).ncard = 2
    rw [← cov s(v,x) h]
    symm
    refine ncard_congr (fun i _ => label s(v,x) i) (fun i hi => ⟨i, hi, rfl⟩)
      (fun _ _ _ _ he => inj he) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  have deg (v : V) (c : Fin k ⊕ V) :
      {x | c ∈ F v x}.ncard ≤ 2 ∧
      ({x | c ∈ F v x}.ncard = 1 ↔ G.Adj a v ∧ (c = .inr v ∨ c = .inr (σ v))) := by
    cases c with
    | inl i =>
      by_cases h : {x | (Sum.inl i : Fin k ⊕ V) ∈ F v x}.Nonempty
      · obtain ⟨w, j, hj, e⟩ := h
        change label s(v,w) j = Sum.inl i at e
        have jt : ¬ j = t := by
          intro hj'
          subst hj'
          simp [label] at e
        have ji : j = i := by simpa [label, jt] using e
        subst j
        have eq : {x | (Sum.inl i : Fin k ⊕ V) ∈ F v x} =
            {x | s(v,x) ∈ (face i).2.edges} := by
          ext x
          constructor
          · rintro ⟨l, hl, he⟩
            change label s(v,x) l = Sum.inl i at he
            have lt : ¬ l = t := by
              intro hl'
              subst hl'
              simp [label] at he
            have le : l = i := by simpa [label, lt] using he
            subst l
            exact hl
          · exact fun hx => ⟨i, hx, if_neg jt⟩
        rw [eq, two _ (cyc i) v ⟨w, hj⟩]
        simp
      rw [Set.not_nonempty_iff_eq_empty.mp h]
      simp
    | inr i =>
      have eq : {x | (Sum.inr i : Fin k ⊕ V) ∈ F v x} =
          {x | s(v,x) ∈ (face t).2.edges ∧ b s(v,x) = i} := by
        ext x
        constructor
        · rintro ⟨j, hj, he⟩
          change label s(v,x) j = Sum.inr i at he
          have jt : j = t := by
            by_contra hjt
            simp [label, hjt] at he
          have bi : b s(v,x) = i := by simpa [label, jt] using he
          exact ⟨jt ▸ hj, bi⟩
        · rintro ⟨hx, he⟩
          exact ⟨t, hx, by simp [label, he]⟩
      rw [eq]
      simpa only [Sum.inr.injEq, mem_neighborSet] using
        arcDegree _ σ moved b _ (cyc t) hits corners v i
  refine ⟨Fin k ⊕ V, inferInstance, F, Sum.inr, σ, cycle, moved,
    fun _ _ _ _ h => Sum.inr.inj h, ?_, adj, size, deg, ?_⟩
  · intro x y
    change B s(x,y) = B s(y,x)
    rw [Sym2.eq_swap]
  intro v _ _ P cl
  have even (x : V) : (F v x).ncard = 0 ∨ (F v x).ncard = 2 := by
    by_cases h : (F v x).Nonempty
    · obtain ⟨i, hi⟩ := h
      exact Or.inr (size v x (adj v x i hi))
    exact Or.inl (by rw [Set.not_nonempty_iff_eq_empty.mp h, ncard_empty])
  let i : Fin k ⊕ V := .inr v
  let j : Fin k ⊕ V := .inr (σ v)
  have same (hv : G.Adj a v) : P i ↔ P j := by
    have rest (c : Fin k ⊕ V) (ci : c ≠ i) (cj : c ≠ j) :
        {x | c ∈ F v x}.ncard = 0 ∨ {x | c ∈ F v x}.ncard = 2 := by
      obtain ⟨le, iff⟩ := deg v c
      have hn := mt iff.mp (fun h => h.2.elim ci cj)
      omega
    exact ⟨parity (F v) even i j ((deg v i).2.mpr ⟨hv, Or.inl rfl⟩) rest P cl,
      parity (F v) even j i ((deg v j).2.mpr ⟨hv, Or.inr rfl⟩)
        (fun c cj ci => rest c ci cj) P cl⟩
  have transfer (e d : Sym2 V) (l : Fin k) (ve : v ∈ e) (vd : v ∈ d)
      (he : e ∈ (face l).2.edges) (hd : d ∈ (face l).2.edges) :
      P (label e l) → P (label d l) := by
    by_cases ht : l = t
    · simp only [label, if_pos ht]
      rw [ht] at he hd
      obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp ve
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp vd
      obtain ⟨w, z, ne, hw, hz, colors⟩ := corners v ⟨x, he⟩
      have pair : ({w,z} : Set V) = {l | s(v,l) ∈ (face t).2.edges} := by
        refine eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
        · rintro l (rfl | rfl)
          · exact hw
          · exact hz
        · rw [ncard_pair ne, two _ (cyc t) v ⟨x, he⟩]
      have cases' (l : V) (hl : s(v,l) ∈ (face t).2.edges) : l = w ∨ l = z :=
        by
          change l ∈ ({w,z} : Set V)
          rw [pair]
          exact hl
      have agree : P (.inr (b s(v,w))) ↔ P (.inr (b s(v,z))) := by
        rcases colors with ⟨hv, hw', hz'⟩ | ⟨_, eq⟩
        · rw [hw', hz']
          exact same hv
        rw [eq]
      rcases cases' x he with ex | ex <;> rcases cases' y hd with ey | ey <;>
        rw [ex, ey] <;> first | exact id | exact agree.mp | exact agree.mpr
    simp [label, ht]
  have closed (e : Sym2 V) (ve : v ∈ e) (c : Fin k ⊕ V) (hc : c ∈ B e) (pc : P c) :
      ∀ d ∈ B e, P d := by
    obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp ve
    exact fun d hd => cl x c hc d hd pc
  intro x y c hc d hd pc
  have path := link v s(v,x) (adj v x c hc) s(v,y) (adj v y d hd) (by simp) (by simp)
  suffices ∀ e, Relation.ReflTransGen (CornerAdj face v) s(v,x) e → ∀ l ∈ B e, P l from
    this _ path d hd
  intro e run
  induction run with
  | refl => exact closed s(v,x) (by simp) c hc pc
  | tail _ h ih =>
    obtain ⟨l, _, vd, ve, hm, hn⟩ := h
    exact closed _ ve (label _ l) ⟨l, hn, rfl⟩
      (transfer _ _ l vd ve hm hn (ih _ ⟨l, hm, rfl⟩))

end Helpers

theorem main : H1 → H2 →
    OMA.R_opg_the_circular_embedding_conjecture_R2.H2 := by
  classical
  intro h1 h2 V inst S G hs supp conn a ha maxa nw del
  by_cases face : ∃ (k : ℕ) (face : Fin k → Σ u : V, (G.deleteIncidenceSet a).Walk u u),
      (∀ i, (face i).2.IsCycle) ∧
      (∀ e ∈ (G.deleteIncidenceSet a).edgeSet, {i | e ∈ (face i).2.edges}.ncard = 2) ∧
      (∀ v : V, ∀ e ∈ (G.deleteIncidenceSet a).edgeSet,
        ∀ d ∈ (G.deleteIncidenceSet a).edgeSet, v ∈ e → v ∈ d →
          Relation.ReflTransGen (CornerAdj face v) e d) ∧
      ∃ i, ∀ v, G.Adj a v → v ∈ (face i).2.support
  · obtain ⟨k, p, cyc, cov, link, t, hits⟩ := face
    exact splitFace G a ha p cyc cov link t hits
  by_cases high : ∃ v, v ≠ a ∧ 4 ≤ (G.neighborSet v).ncard
  · exact h2 V S G hs supp conn a ha maxa nw del face high
  have low (v : V) (hv : v ≠ a) : (G.neighborSet v).ncard ≤ 3 := by
    have h : ¬4 ≤ (G.neighborSet v).ncard := fun e => high ⟨v, hv, e⟩
    omega
  obtain ⟨C, fin, F, f, σ, cy, mv, inj, sym, sub, cov, deg⟩ :=
    h1 V S G hs supp conn a ha maxa nw del face low
  exact ⟨C, fin, F, f, σ, cy, mv, inj, sym, sub, cov, deg,
    fun v hv h => (high ⟨v, hv, h⟩).elim⟩

end OMA.R_opg_the_circular_embedding_conjecture_R2_H2_R1
