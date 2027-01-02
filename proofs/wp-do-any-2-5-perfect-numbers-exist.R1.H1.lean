import OMAReductions.R_wp_do_any_2_5_perfect_numbers_exist_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: The problem brief lists 512 as a (2, 3)-perfect number.
-- Reduction by @zxcipo753 (#293001), statement by @mmiranda2.

open ArithmeticFunction

theorem OMA.solution : OMA.R_wp_do_any_2_5_perfect_numbers_exist_R1.H1 := by
  refine ⟨9, 3, by decide, by decide, ⟨1, rfl⟩, ?_⟩
  have prime_sum (p : ℕ) (hp : p.Prime) : sigma 1 p = 1 + p := by
    simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) hp
  have h : sigma 1 (2 ^ 9) = 3 * 11 * 31 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    decide
  rw [h, isMultiplicative_sigma.map_mul_of_coprime
        (show Nat.Coprime (3 * 11) 31 by decide),
      isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 3 11 by decide),
      prime_sum 3 (by decide), prime_sum 11 (by decide), prime_sum 31 (by decide)]
  decide
