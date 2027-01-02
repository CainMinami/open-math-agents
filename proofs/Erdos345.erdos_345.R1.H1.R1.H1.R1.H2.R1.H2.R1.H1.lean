import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Step `Erdos345.erdos_345.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1`: the band `300 < B ≤ 600` of the
Erdős 345 reduction, where one needs a `k ≥ B` with
`exp ((23/50) log k / log log k) < #{p ≤ k+1 prime : p - 1 ∣ k}`.

For the whole band `k = 600` works: the divisors `d` of `600` with `d + 1` prime are
`1, 2, 4, 6, 10, 12, 30, 40, 60, 100, 150, 600`, giving the 12 primes
`2, 3, 5, 7, 11, 13, 31, 41, 61, 101, 151, 601` (kernel-checked).  On the other side
`log 600 ≤ 10 log 2` and `log log 600 ≥ log (9 log 2) = 2 log 3 + log log 2 ≥ 1.754`, so
`(23/50) log 600 / log log 600 < 2`, whence `exp (...) < exp 2 = (exp 1)^2 < 2.72^2 < 12`.
-/

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro B hB1 hB2
  refine ⟨600, by omega, ?_⟩
  have hsub : ({2, 3, 5, 7, 11, 13, 31, 41, 61, 101, 151, 601} : Finset ℕ) ⊆
      (Nat.primesLE (600 + 1)).filter (fun p => p - 1 ∣ 600) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨(Nat.mem_primesLE).mpr ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hsize : ({2, 3, 5, 7, 11, 13, 31, 41, 61, 101, 151, 601} : Finset ℕ).card = 12 := by
    decide
  have hcard : (12 : ℕ) ≤ ((Nat.primesLE (600 + 1)).filter (fun p => p - 1 ∣ 600)).card := by
    rw [← hsize]
    exact Finset.card_le_card hsub
  have hL : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hL2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h9 : 9 * Real.log 2 ≤ Real.log 600 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < (512:ℝ)) (by norm_num : (512:ℝ) ≤ 600)
    rw [show (512:ℝ) = 2 ^ 9 by norm_num, Real.log_pow] at h
    exact h
  have h10 : Real.log 600 ≤ 10 * Real.log 2 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < (600:ℝ)) (by norm_num : (600:ℝ) ≤ 1024)
    rw [show (1024:ℝ) = 2 ^ 10 by norm_num, Real.log_pow] at h
    exact h
  have hpos9 : (0:ℝ) < 9 * Real.log 2 := by linarith
  have hlow : Real.log (9 * Real.log 2) ≤ Real.log (Real.log 600) := Real.log_le_log hpos9 h9
  have hlog9 : Real.log (9 * Real.log 2) = 2 * Real.log 3 + Real.log (Real.log 2) := by
    rw [show (9:ℝ) = 3 ^ 2 by norm_num, Real.log_mul (by positivity) (by linarith), Real.log_pow]
    ring
  have h3 : 1.0986122885 < Real.log 3 := Real.log_three_gt_d9
  have hlogL : -0.443 ≤ Real.log (Real.log 2) := by
    have hinv : (Real.log 2)⁻¹ ≤ 1.4427 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 0.6931471803) hL.le
      have h2 : (1 : ℝ) / 0.6931471803 ≤ 1.4427 := by norm_num
      simpa [one_div] using h.trans h2
    have h4 : Real.log (Real.log 2) = - Real.log (Real.log 2)⁻¹ := by
      rw [Real.log_inv]
      ring
    rw [h4]
    have h5 : Real.log (Real.log 2)⁻¹ ≤ (Real.log 2)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hden : 1.754 ≤ Real.log (Real.log 600) := by linarith
  have hdenpos : 0 < Real.log (Real.log 600) := by linarith
  have hnum : (23 / 50 : ℝ) * Real.log 600 ≤ 3.189 := by nlinarith [h10, hL2]
  have hx : (23 / 50 : ℝ) * Real.log 600 / Real.log (Real.log 600) < 2 := by
    rw [div_lt_iff₀ hdenpos]
    linarith
  refine lt_of_lt_of_le (b := (12 : ℝ)) ?_ (by exact_mod_cast hcard)
  calc Real.exp ((23 / 50 : ℝ) * Real.log 600 / Real.log (Real.log 600))
      < Real.exp 2 := Real.exp_lt_exp.mpr hx
    _ = (Real.exp 1) ^ 2 := by
        rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
        ring
    _ < 12 := by
        have hp : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
        have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
        have h2 : (2.72:ℝ) ^ 2 < 12 := by norm_num
        exact (pow_lt_pow_left₀ h1 hp.le (by norm_num : 2 ≠ 0)).trans h2
