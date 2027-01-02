import OMAStatements.S_mo_443051_c2
import Mathlib

namespace W5_443051

open OMA.S_mo_443051_c2

lemma sqrt_det {d : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (_hg : 0 < g.det) (f : ℝ) (hf : 0 < f) :
    Real.sqrt (f • g).det = Real.sqrt f ^ d * Real.sqrt g.det := by
  rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity)]
  congr 1
  have h1 : f ^ d = (Real.sqrt f ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hf.le]
  rw [h1, Real.sqrt_sq (by positivity)]

lemma scale {d : ℕ} (g h : Matrix (Fin d) (Fin d) ℝ) (hg : 0 < g.det) (f : ℝ) (hf : 0 < f) :
    L (f • g) h = Real.sqrt f ^ d / f * L g h := by
  unfold L
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg.ne'
  have hinv : (f • g)⁻¹ = f⁻¹ • g⁻¹ := by
    have := Matrix.inv_smul' (A := g) (Units.mk0 f hf.ne') hu
    simpa [Units.smul_def, Units.val_inv_eq_inv_val] using this
  rw [hinv, Matrix.smul_mul, Matrix.trace_smul, sqrt_det g hg f hf, smul_eq_mul]
  field_simp

end W5_443051

open W5_443051 OMA.S_mo_443051_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_443051_c2.main := by
  intro d g h hg
  refine ⟨fun f hf => scale g h hg f hf, fun hne hinv => ?_, fun hd f hf hf1 => ?_⟩
  · have h4 := hinv 4 (by norm_num)
    rw [scale g h hg 4 (by norm_num)] at h4
    have h2 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2] at h4
    have h5 : (2 : ℝ) ^ d / 4 = 1 := by
      have := mul_right_cancel₀ hne (h4.trans (one_mul _).symm)
      exact this
    have h6 : (2 : ℝ) ^ d = 2 ^ 2 := by linarith [h5, show (2:ℝ)^d = 2^d / 4 * 4 by ring]
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h6)
  · rw [sqrt_det g hg f hf]
    intro heq
    have hs : 0 < Real.sqrt g.det := Real.sqrt_pos.mpr hg
    have h1 : Real.sqrt f ^ d = 1 := by
      have := mul_right_cancel₀ hs.ne' (heq.trans (one_mul _).symm)
      exact this
    have h2 : Real.sqrt f = 1 := by
      rcases (pow_eq_one_iff_of_nonneg (Real.sqrt_nonneg f) (by omega)).mp h1 with h
      exact h
    apply hf1
    have := Real.sq_sqrt hf.le
    rw [h2] at this
    linarith
