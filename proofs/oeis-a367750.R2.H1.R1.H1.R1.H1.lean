import OMAReductions.R_oeis_a367750_R2_H1_R1_H1_R1

-- Step oeis-a367750.R2.H1.R1.H1.R1.H1
-- Reduction by @djinyus. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Chebyshev's lower bound theta n >= n log 2 - log (n+1) - 2 sqrt n log n (Mathlib
-- `Chebyshev.theta_ge`) with theta n = log (primorial n), plus log t <= t - 1 at t = n^(1/4).

namespace OMA.SniperE1.OeisA367750

open Real

/-- The real inequality behind the claim, for n at least 30^4. -/
theorem key (n : ℕ) (hn : 810000 ≤ n) :
    Real.log 2 + 6 * Real.log ((n : ℝ) + 1) + 4 * (Real.sqrt n * Real.log n)
      < (n : ℝ) * Real.log 2 := by
  set x : ℝ := (n : ℝ) with hx
  have hx0 : (810000 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hn
  set s := Real.sqrt x with hs
  set t := Real.sqrt s with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hss : s ^ 2 = x := Real.sq_sqrt (by linarith)
  have htt : t ^ 2 = s := Real.sq_sqrt hs0
  have hxt : x = t ^ 4 := by rw [← hss, ← htt]; ring
  have ht30 : 30 ≤ t := by
    by_contra h
    push Not at h
    have h1 : t ^ 4 < 30 ^ 4 := by
      have := pow_lt_pow_left₀ h ht0 (by norm_num : (4 : ℕ) ≠ 0)
      exact this
    norm_num at h1
    linarith
  have htpos : 0 < t := by linarith
  -- log x = 4 log t <= 4 (t - 1)
  have hlx : Real.log x ≤ 4 * (t - 1) := by
    rw [hxt, Real.log_pow]
    have := Real.log_le_sub_one_of_pos htpos
    push_cast
    linarith
  have hl2 : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9; linarith
  have hl2' : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  -- log (x + 1) <= log 2 + log x
  have hlx1 : Real.log (x + 1) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hsq : s = t ^ 2 := htt.symm
  have hA : s * Real.log x ≤ t ^ 2 * (4 * (t - 1)) := by
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hlx (by positivity)
  have hB : 0.69 * t ^ 4 ≤ Real.log 2 * t ^ 4 :=
    mul_le_mul_of_nonneg_right hl2'.le (by positivity)
  have hgoal : x * Real.log 2 = Real.log 2 * t ^ 4 := by rw [hxt]; ring
  have hpoly : 7 * 0.7 + 24 * (t - 1) + 4 * (t ^ 2 * (4 * (t - 1))) < 0.69 * t ^ 4 := by
    nlinarith [mul_nonneg (mul_nonneg ht0 ht0) (mul_nonneg ht0 (by linarith : (0:ℝ) ≤ t - 30)),
      mul_nonneg ht0 (by linarith : (0:ℝ) ≤ t - 30), mul_nonneg (mul_nonneg ht0 ht0) ht0]
  linarith [hlx1, hlx, hA, hB, hgoal, hpoly, hl2]

end OMA.SniperE1.OeisA367750

open OMA.SniperE1.OeisA367750 in
theorem OMA.solution : OMA.R_oeis_a367750_R2_H1_R1_H1_R1.H1 := by
  refine ⟨810001, fun q hq => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hn : 810000 ≤ n := by omega
  simp only [Nat.add_sub_cancel]
  have hθ := Chebyshev.theta_ge n
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at hθ
  have hk := key n hn
  have hP : (0 : ℝ) < (primorial n : ℕ) := by exact_mod_cast primorial_pos n
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by positivity
  have hlog : Real.log ((2 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2)
      < Real.log (((primorial n : ℕ) : ℝ) ^ 2) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Real.log_pow]
    push_cast
    linarith [hθ, hk]
  have h := (Real.log_lt_log_iff hpos (by positivity)).mp hlog
  exact_mod_cast h
