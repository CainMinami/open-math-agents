import OMAStatements.S_oeis_a074760_c2
import Mathlib

namespace W74760
open OMA.S_oeis_a074760_c2 Real

lemma xi_diff : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

lemma xi_eq (s : ℂ) (h1 : s ≠ 1) (hn : ∀ n : ℕ, s ≠ -2 * (n : ℂ)) :
    xi s = s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  have h0 : s ≠ 0 := by simpa using hn 0
  have h2 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hG : Complex.Gammaℝ s ≠ 0 := by
    rw [Ne, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, h⟩
    exact hn n (by rw [h]; ring)
  rw [riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, mul_assoc (s * (s - 1) / 2),
      ← Complex.Gammaℝ_def, mul_assoc, mul_div_cancel₀ _ hG, xi]
  field_simp
  ring

lemma xi_one : xi 1 = 1 / 2 := by simp [xi]

lemma xi_deriv : HasDerivAt xi (completedRiemannZeta₀ 1 / 2) 1 := by
  have hL := (differentiable_completedZeta₀ 1).hasDerivAt
  have h1 : HasDerivAt (fun s : ℂ => s * (s - 1)) 1 1 := by
    have h := (hasDerivAt_id' (1 : ℂ)).fun_mul ((hasDerivAt_id' (1 : ℂ)).sub_const 1)
    have e : (1 * ((1 : ℂ) - 1) + 1 * 1) = 1 := by norm_num
    rw [e] at h
    exact h
  have h := ((h1.fun_mul hL).add_const 1).div_const 2
  have e : (1 * completedRiemannZeta₀ 1 + 1 * ((1 : ℂ) - 1) * deriv completedRiemannZeta₀ 1) / 2
      = completedRiemannZeta₀ 1 / 2 := by ring
  rw [e] at h
  exact h

lemma lam : lambda 1 = completedRiemannZeta₀ 1 := by
  have h := xi_deriv.clog (by rw [xi_one]; left; norm_num)
  simp only [lambda, iteratedDeriv_one, Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [h.deriv, xi_one]
  ring

lemma logpi_lo : 33 / 20 * log 2 < log π := by
  have h : log ((2 : ℝ) ^ 33) < log (π ^ 20) := by
    apply log_lt_log (by positivity)
    calc (2 : ℝ) ^ 33 < 3.14 ^ 20 := by norm_num
      _ < π ^ 20 := pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by norm_num)
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

lemma logpi_hi : log π < 38 / 23 * log 2 := by
  have h : log (π ^ 23) < log ((2 : ℝ) ^ 38) := by
    apply log_lt_log (by positivity)
    calc π ^ 23 < 3.1416 ^ 23 := pow_lt_pow_left₀ pi_lt_d4 (by positivity) (by norm_num)
      _ < (2 : ℝ) ^ 38 := by norm_num
  rw [log_pow, log_pow] at h
  push_cast at h
  linarith

lemma log4pi : log (4 * π) = 2 * log 2 + log π := by
  rw [log_mul (by norm_num) pi_ne_zero, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  norm_num

lemma h127 : (5.4253 : ℚ) < harmonic 127 := by decide +kernel
lemma h128 : harmonic 128 < (5.4332 : ℚ) := by decide +kernel

lemma g_lo : 5.4253 - 7 * log 2 < eulerMascheroniConstant := by
  have h := eulerMascheroniSeq_lt_eulerMascheroniConstant 127
  have h1 : (5.4253 : ℝ) < (harmonic 127 : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 h127
    norm_num at this ⊢
  rw [eulerMascheroniSeq, show ((127 : ℕ) : ℝ) + 1 = 2 ^ 7 by norm_num, log_pow] at h
  push_cast at h h1
  linarith

lemma g_hi : eulerMascheroniConstant < 5.4332 - 7 * log 2 := by
  have h := eulerMascheroniConstant_lt_eulerMascheroniSeq' 128
  have h1 : (harmonic 128 : ℝ) < (5.4332 : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).2 h128
    norm_num at this ⊢
  rw [eulerMascheroniSeq', if_neg (by norm_num), show ((128 : ℕ) : ℝ) = 2 ^ 7 by norm_num, log_pow] at h
  push_cast at h h1
  linarith

end W74760

theorem OMA.solution : type_of% @OMA.S_oeis_a074760_c2.main := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have a1 := W74760.logpi_lo
  have a2 := W74760.logpi_hi
  have a3 := W74760.g_lo
  have a4 := W74760.g_hi
  refine ⟨W74760.xi_diff, W74760.xi_eq, ?_, ?_, ?_⟩
  · rw [W74760.lam, completedRiemannZeta₀_one]
    push_cast [Complex.ofReal_log (show (0 : ℝ) ≤ 4 * Real.pi by positivity)]
    ring
  · rw [W74760.log4pi]; norm_num at *; linarith
  · rw [W74760.log4pi]; norm_num at *; linarith
