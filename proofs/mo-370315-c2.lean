import OMAStatements.S_mo_370315_c2

open CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_370315_c2.main := by
  constructor
  · intro C _ _
    -- Mathlib's coproduct reindexing, singleton and sigma isomorphisms give the tensor.
    refine' ⟨{ T := fun X => ∐ X
               act := fun _ _ e f => Sigma.map' e f
               one := fun _ => coproductUniqueIso _
               flat := fun X => sigmaSigmaIso _ X, .. }, fun _ => rfl⟩ <;> intros <;> ext <;>
      simp [Sigma.map'] <;> first | rfl | apply Category.id_comp
  -- Sums of extended nonnegative reals: every coherence law holds in a thin category.
  · refine ⟨by
      refine' { T := fun X => ∑' i, X i
                act := fun _ Y e f => homOfLE <|
                  (ENNReal.tsum_le_tsum fun i => leOfHom (f i)).trans_eq (e.tsum_eq Y)
                one := fun _ => eqToIso (by simp)
                flat := fun X => eqToIso (ENNReal.tsum_sigma X).symm, .. } <;> intros <;> rfl,
      fun _ => rfl, tsum_empty, tsum_bool, by norm_num⟩
