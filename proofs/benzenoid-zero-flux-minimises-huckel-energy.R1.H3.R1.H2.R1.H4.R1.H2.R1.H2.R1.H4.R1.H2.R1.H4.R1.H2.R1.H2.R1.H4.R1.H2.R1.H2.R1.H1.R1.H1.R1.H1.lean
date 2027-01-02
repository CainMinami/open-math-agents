import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step benzenoid-zero-flux-minimises-huckel-energy.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H4.R1.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1
-- Reduction by @damred. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- The 12x12 matrix is the block matrix [[A, xI], [xI, D]] with x = i*v0. For x = 0 it is
-- block diagonal. Otherwise swapping the two column blocks (an even permutation) and taking
-- the Schur complement of the invertible block xI gives det(x^2 I - D A), which equals
-- det(x^2 I - A D) by the Weinstein-Aronszajn identity, i.e. det(A D + v0^2 I).
open Matrix in
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  have key : ∀ (A D : Matrix (Fin 6) (Fin 6) ℂ) (x : ℂ) (M : Matrix (Fin 12) (Fin 12) ℂ),
      (∀ i j, M i j = fromBlocks A (diagonal fun _ => x) (diagonal fun _ => x) D
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)) →
      M.det = (A * D - x ^ 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ)).det := by
    intro A D x M hM
    have hM' : M = (fromBlocks A (diagonal fun _ => x) (diagonal fun _ => x) D).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext i j; exact hM i j
    rw [hM', det_submatrix_equiv_self, ← smul_one_eq_diagonal]
    by_cases hx : x = 0
    · subst hx
      simp [det_fromBlocks_zero₂₁, det_mul]
    · set B := x • (1 : Matrix (Fin 6) (Fin 6) ℂ) with hB
      have hsw : (fromBlocks A B B D).submatrix id (Equiv.sumComm _ _) = fromBlocks B A D B := by
        ext i j; rcases i with i | i <;> rcases j with j | j <;> rfl
      have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 6) (Fin 6)) = 1 := by decide
      have h1 := det_permute' (Equiv.sumComm (Fin 6) (Fin 6)) (fromBlocks A B B D)
      rw [hsw, hsign] at h1
      simp only [Units.val_one, Int.cast_one, one_mul] at h1
      rw [← h1]
      let _ : Invertible B := ⟨x⁻¹ • 1, by simp [hB, smul_smul, hx], by simp [hB, smul_smul, hx]⟩
      rw [det_fromBlocks₁₁, show ⅟B = x⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℂ) from rfl, ← det_mul]
      have e1 : B * (B - D * (x⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℂ)) * A) = x ^ 2 • 1 - D * A := by
        rw [hB, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul]
        rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hx, one_smul, sq]
      rw [e1]
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      have e2 : ∀ P Q : Matrix (Fin 6) (Fin 6) ℂ, x ^ 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ) - P * Q
          = x ^ 2 • (1 - ((x ^ 2)⁻¹ • P) * Q) := by
        intro P Q
        rw [smul_sub, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hx2, one_smul]
      rw [e2, det_smul, det_one_sub_mul_comm, Matrix.mul_smul, ← Matrix.smul_mul, ← det_smul, ← e2]
      rw [show A * D - x ^ 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ) = -(x ^ 2 • 1 - A * D) by abel,
        det_neg]
      norm_num
  intro v φ A D M
  rw [key (A φ) (D φ) (Complex.I * (v 0 : ℂ)) (M φ) ?_]
  · congr 1
    rw [mul_pow, Complex.I_sq, neg_one_mul, neg_smul, sub_neg_eq_add]
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
