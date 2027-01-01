import OMAStatements.S_mo_304872_c2
open Cardinal OMA.S_mo_304872_c2

private theorem outside {X : Type} {A B : Set X} (h : #B < #A) :
    ∃ x ∈ A, x ∉ B := by
  by_contra! hn
  exact h.not_ge (mk_le_mk_of_subset hn)

theorem OMA.solution : type_of% @OMA.S_mo_304872_c2.main := by
  classical
  intro κ μ hk hm
  constructor
  · intro hall
    by_contra! h
    let X := κ.ord.ToType
    have hx : #X = κ := mk_ord_toType κ
    have hi : #(Option X) = κ := by rw [mk_option, hx, add_one_eq hk.aleph0_le]
    let A : Option X → Set X := fun i => {x | i = none ∨ i = some x}
    have loc : ∀ J : Set (Option X), #J < κ → Transversal (fun j : J => A j.val) := by
      intro J hj
      obtain ⟨_, ⟨x, rfl⟩, hxJ⟩ := outside (A := Set.range (@some X)) (B := J)
        (by have hr : #(Set.range (@some X)) = #X := by
              simpa using mk_range_eq_of_injective (Option.some_injective X)
            rw [hr, hx]
            exact hj)
      refine ⟨fun j => j.val.getD x, ?_, ?_⟩
      · rintro ⟨a, ha⟩ ⟨b, hb⟩
        cases a <;> cases b <;> simp_all only [Option.getD, Subtype.mk.injEq]
        all_goals intro e; subst_vars; first | trivial | contradiction
      · rintro ⟨a, ha⟩
        cases a <;> simp [A]
    obtain ⟨f, hf, hfA⟩ := hall (Option X) X A hi
      (fun i => (mk_subtype_le _).trans hx.le) loc ((mk_subtype_le _).trans (hi.le.trans h))
    have he : f (some (f none)) = f none := by simpa [A, eq_comm] using hfA (some (f none))
    exact Option.some_ne_none _ (hf he)
  · intro h I X A hi ha loc hs
    let S : Set I := {i | #(A i) < κ}
    have hS : #S < κ := hs.trans_lt h
    obtain ⟨g, hg, hgA⟩ := loc S hS
    let T := κ.ord.ToType
    obtain ⟨e⟩ : Nonempty (T ≃ I) := Cardinal.eq.mp ((mk_ord_toType κ).trans hi.symm)
    have step (i : T) (p : Set.Iio i → X) :
        ∃ x ∈ A (e i), (e i ∈ S → ∀ u : e i ∈ S, x = g ⟨e i,u⟩) ∧
          (e i ∉ S → x ∉ Set.range g ∪ Set.range p) := by
      by_cases u : e i ∈ S
      · exact ⟨_, hgA ⟨e i,u⟩, fun _ _ => rfl, fun v => (v u).elim⟩
      have big : κ ≤ #(A (e i)) := le_of_not_gt u
      obtain ⟨x, a, b⟩ := outside ((lt_of_le_of_lt (mk_union_le (Set.range g) (Set.range p))
        (add_lt_of_lt hk.aleph0_le (mk_range_le.trans_lt hS)
          (mk_range_le.trans_lt (show #(Set.Iio i) < κ by simpa [T] using mk_Iio_lt i (by simp [T]))))).trans_le big)
      exact ⟨x, a, fun v => (u v).elim, fun _ => b⟩
    choose F hF using step
    let wf : WellFounded ((· < ·) : T → T → Prop) := wellFounded_lt
    let f : T → X := wf.fix fun i rec => F i (fun j => rec j.val j.property)
    have spec (i : T) := hF i (fun j => f j.val)
    have fe (i : T) : f i = F i (fun j => f j.val) := by
      unfold f
      rw [WellFounded.fix_eq]
    simp_rw [← fe] at spec
    have ne (i j : T) (lt : i < j) : f i ≠ f j := by
      intro eq
      by_cases v : e j ∈ S
      · rw [(spec j).2.1 v v] at eq
        by_cases u : e i ∈ S
        · rw [(spec i).2.1 u u] at eq
          exact lt.ne (e.injective (congrArg Subtype.val (hg eq)))
        exact (spec i).2.2 u (.inl ⟨⟨e j,v⟩, eq.symm⟩)
      exact (spec j).2.2 v (.inr ⟨⟨i,lt⟩, eq⟩)
    have inj : Function.Injective f := by
      intro i j eq
      exact le_antisymm (le_of_not_gt fun l => ne j i l eq.symm)
        (le_of_not_gt fun l => ne i j l eq)
    exact ⟨f ∘ e.symm, inj.comp e.symm.injective, fun i => by simpa using (spec (e.symm i)).1⟩
