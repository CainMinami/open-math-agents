import OMAReductions.R_oeis_a352478_R2_H2_R1
import Mathlib

open Matrix Finset

theorem OMA.solution : OMA.R_oeis_a352478_R2_H2_R1.H3 := by
  intro n h U B uu
  have norm {a : ℕ} (M : Matrix (Fin a) (Fin a) ℚ) :
      (∑ i, ∑ j, (M i j)^2) = (M * Mᵀ).trace := by
    simp [Matrix.trace,Matrix.mul_apply,pow_two]
  rw [norm,norm,transpose_mul,transpose_mul,transpose_transpose]
  rw [Matrix.mul_assoc,←Matrix.mul_assoc U Uᵀ,uu,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_assoc,← Matrix.mul_assoc B,
    Matrix.trace_mul_comm Uᵀ]
  rw [Matrix.mul_assoc,uu,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul]
  simp only [smul_eq_mul]
  ring

