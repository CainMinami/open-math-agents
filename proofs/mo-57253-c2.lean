import OMAStatements.S_mo_57253_c2

open Matrix Polynomial
open scoped ComplexOrder
open scoped Matrix.Norms.L2Operator MatrixOrder

private lemma restrict_norm {n : ℕ} (k : Fin (n + 2)) :
    ‖(1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).submatrix id k.succAbove‖ ≤ 1 := by
  let P := (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).submatrix id k.succAbove
  have hp : Pᴴ * P = 1 := by
    unfold P
    rw [conjTranspose_submatrix, conjTranspose_one, ← submatrix_mul _ _ _ _ _ Function.bijective_id,
      one_mul, submatrix_one _ Fin.succAbove_right_injective]
  have he := l2_opNorm_conjTranspose_mul_self P
  rw [hp, norm_one] at he
  change ‖P‖ ≤ 1
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_57253_c2.main := by
  intro n M h i j U D B
  constructor
  · have hs : M = U * D * Uᴴ := h.isHermitian.spectral_theorem
    have hb : B = U.submatrix j.succAbove id *
        (D * (U.submatrix i.succAbove id)ᴴ) := by
      unfold B
      rw [hs, Matrix.mul_assoc, submatrix_mul _ _ _ id _ Function.bijective_id,
        submatrix_mul D _ _ id _ Function.bijective_id, submatrix_id_id, conjTranspose_submatrix]
    rw [hb, ← Matrix.mul_assoc D, charpoly_mul_comm_of_le (D * (U.submatrix i.succAbove id)ᴴ) (U.submatrix j.succAbove id) (by simp)]
    simp
  · refine ⟨‖M‖, ⟨CStarAlgebra.norm_mem_spectrum_of_nonneg h.nonneg,
      fun x hx => (Real.le_norm_self x).trans (spectrum.norm_le_norm_of_mem hx)⟩, ?_⟩
    intro z hz
    apply (spectrum.norm_le_norm_of_mem hz).trans
    let P := fun k : Fin (n + 2) =>
      (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).submatrix id k.succAbove
    have hb : B = (P j)ᴴ * M * P i := by
      unfold P B
      rw [conjTranspose_submatrix, conjTranspose_one]
      conv_rhs => lhs; rhs; rw [← submatrix_id_id M]
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul,
          ← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_one]
    rw [hb]
    refine (l2_opNorm_mul _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (restrict_norm i)).trans ?_
    refine (l2_opNorm_mul _ _).trans ?_
    rw [l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) (restrict_norm j)
