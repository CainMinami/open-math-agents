import OMAReductions.R_oeis_a114735_R1

-- Step oeis-a114735.R1.H1
-- Reduction by @chaselario. Proof written by Claude Code (Claude Opus) agents for @GusEllerm.
-- Witness {3, 5}: Phi_15 = X^8 - X^7 + X^5 - X^4 + X^3 - X + 1, obtained by cancelling
-- Phi_1 * Phi_3 * Phi_5 from X^15 - 1 = Phi_1 * Phi_3 * Phi_5 * Phi_15. Every coefficient is
-- -1, 0 or 1.

open Polynomial

theorem OMA.solution : OMA.R_oeis_a114735_R1.H1 := by
  have phi15 : cyclotomic 15 ℤ = X ^ 8 - X ^ 7 + X ^ 5 - X ^ 4 + X ^ 3 - X + 1 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hprod := prod_cyclotomic_eq_X_pow_sub_one (R := ℤ) (by norm_num : 0 < 15)
    have hdiv : Nat.divisors 15 = {1, 3, 5, 15} := by decide
    rw [hdiv, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton, cyclotomic_one,
      cyclotomic_prime ℤ 3, cyclotomic_prime ℤ 5] at hprod
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at hprod
    have hne : (X - 1 : ℤ[X]) * ((1 + X + X ^ 2) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4)) ≠ 0 := by
      refine mul_ne_zero (X_sub_C_ne_zero 1) (mul_ne_zero ?_ ?_)
      · intro h
        have := congrArg (eval 0) h
        simp at this
      · intro h
        have := congrArg (eval 0) h
        simp at this
    apply mul_left_cancel₀ hne
    linear_combination hprod
  refine ⟨{3, 5}, by decide, ?_, ?_⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ⟨by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide⟩
  · intro k
    rw [Finset.prod_pair (by decide), show 3 * 5 = 15 by rfl, phi15]
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
    split_ifs <;> omega
