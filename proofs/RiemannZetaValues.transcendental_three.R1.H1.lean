-- Credit: @longvvy
import OMAReductions.R_RiemannZetaValues_transcendental_three_R1
import Mathlib.RingTheory.Algebraic.Basic

open Polynomial

theorem OMA.solution : OMA.R_RiemannZetaValues_transcendental_three_R1.H1 := by
  constructor
  · rw [Complex.ofReal_tsum, zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
    congr 1
    funext n
    norm_num [Complex.cpow_natCast]
  · intro x _ hpoly
    change ¬ IsAlgebraic ℚ (algebraMap ℝ ℂ x)
    intro hx
    obtain ⟨P, hP, hxP⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr
      ((isAlgebraic_algebraMap_iff Complex.ofReal_injective).mp hx)
    apply hpoly (P * X ^ 2) (mul_ne_zero hP (pow_ne_zero _ X_ne_zero))
    · rw [natDegree_mul hP (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
      omega
    · change aeval x (P * X ^ 2) = 0
      simp [hxP]
