import OMAStatements.S_mo_337462_c2

open OMA.S_mo_337462_c2
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_337462_c2.main := by
  intro R S _ _ _ I A _ _ D _ C _ _ _ _
  let E : (∀ n i, D n →ₗ[R] A i) ≃ (∀ n i, A i ⊗[R] D n →ₗ[A i] A i) :=
    Equiv.piCongrRight fun n => Equiv.piCongrRight fun i =>
      (LinearMap.liftBaseChangeEquiv (R := R) (M := D n) (N := A i) (A i)).toEquiv
  unfold Absolute Relative
  refine ⟨E.subtypeEquiv (by
    intro p
    have ev : ∀ n i (x : D n), E p n i (1 ⊗ₜ[R] x) = p n i x :=
      fun n i x => LinearMap.liftBaseChange_one_tmul (A i) (p n i) x
    have gen : ∀ i, Function.Surjective (E p 1 i) ↔
        Submodule.span (A i) (Set.range (p 1 i)) = ⊤ := by
      intro i
      change Function.Surjective ((p 1 i).liftBaseChange (A i)) ↔ _
      rw [← LinearMap.range_eq_top, LinearMap.range_liftBaseChange]
      rfl
    simp only [ev, gen]), ?_⟩
  intro p n i a x
  rfl
