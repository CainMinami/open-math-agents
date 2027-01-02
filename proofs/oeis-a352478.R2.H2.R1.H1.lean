import OMAReductions.R_oeis_a352478_R2_H2_R1
import Mathlib

open Matrix

theorem OMA.solution : OMA.R_oeis_a352478_R2_H2_R1.H1 := by
  intro n h A Q U ha norm qu
  let V := (2:ℚ)⁻¹ • Uᵀ
  have uv : U * V = 1 := by
    unfold V
    rw [Matrix.mul_smul,norm,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  have hr : Q * (U * A⁻¹ * V) = 1 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,qu,Matrix.mul_assoc U A,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.mul_one,uv]
  have hq : Q.det ≠ 0 := by
    have hd := congrArg Matrix.det hr
    rw [det_mul,det_one] at hd
    intro e
    rw [e,zero_mul] at hd
    exact zero_ne_one hd
  refine ⟨hq,?_⟩
  calc
    _ = Q⁻¹ * (Q * U) * A⁻¹ := by
      rw [← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hq),Matrix.one_mul]
    _ = _ := by
      rw [qu,Matrix.mul_assoc,Matrix.mul_assoc U A,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.mul_one]

