import OMAStatements.S_mo_230512_c2
import Mathlib

namespace W7_230512

open OMA.S_mo_230512_c2

theorem mul2 (i j : Fin 4) : U i * U j = (ζ * ζ) • (s j * s i).permMatrix ℂ := by
  simp only [U, Matrix.permMatrix_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem mul3 (i j : Fin 4) : U i * U j * U i = (ζ * ζ * ζ) • (s i * s j * s i).permMatrix ℂ := by
  rw [mul2]
  simp only [U, Matrix.permMatrix_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]

theorem perm_inj {σ τ : Equiv.Perm (Fin 4)} (h : σ.permMatrix ℂ = τ.permMatrix ℂ) : σ = τ := by
  have hv : (σ.permMatrix ℂ).mulVec (fun j : Fin 4 => ((j : ℕ) : ℂ)) =
      (τ.permMatrix ℂ).mulVec (fun j : Fin 4 => ((j : ℕ) : ℂ)) := by rw [h]
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec] at hv
  ext j
  have := congrFun hv j
  simp only [Function.comp_apply, Nat.cast_inj] at this
  exact this

theorem zeta_ne : ζ ≠ 0 := Complex.exp_ne_zero _

theorem zeta_conj : ζ * star ζ = 1 := by
  rw [ζ, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have : Real.pi * Complex.I / 4 + (starRingEnd ℂ) (Real.pi * Complex.I / 4) = 0 := by
    rw [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp [Complex.conj_ofNat]
    ring
  rw [this, Complex.exp_zero]

theorem zeta_pow : ζ ^ 4 = -1 := by
  rw [ζ, ← Complex.exp_nat_mul]
  have : ((4 : ℕ) : ℂ) * (Real.pi * Complex.I / 4) = Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

end W7_230512

open OMA.S_mo_230512_c2 W7_230512 in
theorem OMA.solution : type_of% @OMA.S_mo_230512_c2.main := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · rw [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, Matrix.conjTranspose_permMatrix,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one, zeta_conj, one_smul]
    · rw [U, Matrix.det_smul, Matrix.det_permutation, Fintype.card_fin, zeta_pow, s,
        Equiv.Perm.sign_swap (by revert i; decide)]
      simp
  · rw [mul3, mul3]
    congr 2
    revert i; decide
  · intro h
    rw [mul2, mul2] at h
    have h2 := perm_inj (smul_right_injective _ (mul_ne_zero zeta_ne zeta_ne) h)
    clear h
    revert h2; revert i; decide
  · rw [mul2, mul2]
    congr 2
    revert i; decide
