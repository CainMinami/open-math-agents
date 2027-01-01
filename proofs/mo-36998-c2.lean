import OMAStatements.S_mo_36998_c2

open OMA.S_mo_36998_c2
open scoped InnerProductSpace ComplexOrder Matrix

private theorem gram_form {A H K : Type} [NonUnitalCStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : A →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (V W : H →L[ℂ] K)
    {n m : ℕ} (X : Matrix (Fin m) (Fin n) A) (ξ : Fin n → H) :
    (∑ i, ∑ j, ⟪ξ i, compression ρ V W ((Xᴴ * X) i j) (ξ j)⟫_ℂ) =
      ∑ k, ⟪orbitSum ρ V (X k) ξ, orbitSum ρ W (X k) ξ⟫_ℂ := by
  simp only [compression, ContinuousLinearMap.comp_apply,
    Matrix.mul_apply,
    Matrix.conjTranspose_apply, map_sum, map_mul, map_star,
    sum_apply, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, orbitSum, sum_inner]
  simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem OMA.solution : type_of% @OMA.S_mo_36998_c2.main := by
  intro A H K _ _ _ _ _ _ _ ρ V W U Z
  unfold CompletelyPositive
  simp only [Pi.sub_apply, sub_apply, inner_sub_right,
    Finset.sum_sub_distrib, gram_form, sub_nonneg]
  constructor
  · intro h n a ξ
    simpa using h n 1 (fun _ => a) ξ
  · intro h n m X ξ
    exact Finset.sum_le_sum fun k _ => h n (X k) ξ
