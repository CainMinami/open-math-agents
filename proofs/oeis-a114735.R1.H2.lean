import OMAReductions.R_oeis_a114735_R1

-- Step oeis-a114735.R1.H2
-- Reduction by @chaselario. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Witness {3, 7, 11}: Phi_231 is flat. Phi_21 comes from expand 7 Phi_3 = Phi_21 * Phi_3 and
-- Phi_231 from expand 11 Phi_21 = Phi_231 * Phi_21 (Mathlib's cyclotomic_expand_eq_cyclotomic_mul),
-- each by cancelling a nonzero factor. Phi_231 has degree totient 231 = 120, and its 121
-- coefficients are checked by `decide`.

open Polynomial

theorem OMA.solution : OMA.R_oeis_a114735_R1.H2 := by
  have phi3 : cyclotomic 3 ℤ = X ^ 2 + X + 1 := by
    rw [cyclotomic_prime ℤ 3]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    ring
  have phi21 : cyclotomic 21 ℤ = X ^ 12 - X ^ 11 + X ^ 9 - X ^ 8 + X ^ 6 - X ^ 4 + X ^ 3 - X + 1 := by
    have h := cyclotomic_expand_eq_cyclotomic_mul (p := 7) (n := 3) (by norm_num) (by norm_num) ℤ
    rw [phi3] at h
    simp only [map_add, map_pow, map_one, expand_X] at h
    have hne : (X ^ 2 + X + 1 : ℤ[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      simp at this
    apply mul_right_cancel₀ hne
    rw [show (3 : ℕ) * 7 = 21 by rfl] at h
    linear_combination -h
  have phi231 : cyclotomic 231 ℤ = X ^ 120 + X ^ 119 + X ^ 118 - X ^ 113 - X ^ 112 - X ^ 111 - X ^ 109 - X ^ 108 - X ^ 107 + X ^ 102 + X ^ 101 + X ^ 100 + X ^ 99 + X ^ 98 + X ^ 97 - X ^ 92 - X ^ 91 - X ^ 90 - X ^ 88 + X ^ 85 + X ^ 81 + X ^ 77 - X ^ 75 - X ^ 74 - X ^ 71 - X ^ 70 + X ^ 68 + X ^ 64 + X ^ 60 + X ^ 56 + X ^ 52 - X ^ 50 - X ^ 49 - X ^ 46 - X ^ 45 + X ^ 43 + X ^ 39 + X ^ 35 - X ^ 32 - X ^ 30 - X ^ 29 - X ^ 28 + X ^ 23 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 + X ^ 18 - X ^ 13 - X ^ 12 - X ^ 11 - X ^ 9 - X ^ 8 - X ^ 7 + X ^ 2 + X + 1 := by
    have h := cyclotomic_expand_eq_cyclotomic_mul (p := 11) (n := 21) (by norm_num) (by norm_num) ℤ
    rw [phi21] at h
    simp only [map_add, map_sub, map_pow, map_one, expand_X] at h
    have hne : (X ^ 12 - X ^ 11 + X ^ 9 - X ^ 8 + X ^ 6 - X ^ 4 + X ^ 3 - X + 1 : ℤ[X]) ≠ 0 := by
      intro h0
      have := congrArg (eval 0) h0
      simp at this
    apply mul_right_cancel₀ hne
    rw [show (21 : ℕ) * 11 = 231 by rfl] at h
    linear_combination -h
  have hdeg : (cyclotomic 231 ℤ).natDegree = 120 := by
    rw [natDegree_cyclotomic, show (231 : ℕ) = 3 * 7 * 11 by rfl,
      Nat.totient_mul (by norm_num), Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num)]
  refine ⟨{3, 7, 11}, by decide, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
  · intro k
    have hprod : (∏ p ∈ ({3, 7, 11} : Finset ℕ), p) = 231 := by decide
    rw [hprod]
    rcases Nat.lt_or_ge 120 k with hk | hk
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [phi231]
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
      revert k
      set_option maxRecDepth 20000 in decide
