import OMAReductions.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1

/-!
The base-seven Leyland gap. A counterexample gives an exponentially
small linear form in two logarithms. An exact determinant estimate
checks all denominators up to 10^30. Beyond that point a polynomial
separation estimate with exponent 10^14 suffices.
-/

namespace OMA.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1_H2_R1
open Real

/-- The elementary approximation forced by a failure of the gap. -/
def H1 : Prop := ∀ k y : ℕ, 600 < k → k ≤ y → y ≤ 2*k →
    10^k ≤ 7^y+y^7 → 7^y+y^7 < 10^k+k^10 →
    (2:ℝ)^k * |(k:ℝ)*log 10 - (y:ℝ)*log 7| < 1

/-- A uniform absolute lower bound from a rational approximation. -/
def H2 : Prop := ∀ k y : ℕ, 0 < k → k ≤ 10^30 →
    1 ≤ (10:ℝ)^40 * |(k:ℝ)*log 10 - (y:ℝ)*log 7|

/-- Remaining polynomial two-logarithm estimate, only for large denominators. -/
def H3 : Prop := ∀ k y : ℕ, 10^30 < k → Nat.Coprime y k →
    117*k ≤ 100*y → 10*y ≤ 12*k →
    1 ≤ exp (10^14 * log (k:ℝ)) * |(k:ℝ)*log 10 - (y:ℝ)*log 7|

lemma exp_bound (k : ℕ) (hk : 10^30 < k) : exp (10^14 * log (k:ℝ)) ≤ 2^k := by
  have h : (10:ℝ)^30 < k := by exact_mod_cast hk
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < k/10^30 by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at ht
  have h10 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10)
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hle : (10:ℝ)^14 * log k ≤ k * log 2 := by
    norm_num at ht
    linarith
  exact (exp_le_exp.mpr hle).trans_eq (by rw [exp_nat_mul,exp_log (by norm_num)])

theorem main : H1 → H2 → H3 → OMA.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ k y hk _ _ hc hl hu he
  by_contra! hf
  have small := h₁ k y hk (by omega) (by omega) he hf
  by_cases h : k ≤ 10^30
  · have hb : (10:ℝ)^40 ≤ 2^k :=
      le_trans (by norm_num : (10:ℝ)^40 ≤ 2^140) (pow_le_pow_right₀ (by norm_num) (by omega))
    exact small.not_ge ((h₂ k y (by omega) h).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
  have hb := exp_bound k (by omega)
  exact small.not_ge ((h₃ k y (by omega) hc hl hu).trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _)))

end OMA.R_oeis_a076980_R1_H1_R1_H2_R1_H2_R1_H2_R1
