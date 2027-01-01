import OMAReductions.R_oeis_a349500_c2_R1

-- Credit: @charlesbreeze, using the earlier local draft with Gemini Neon.
-- Credit: @trnorga for the corrected statement.
-- Source: https://oeis.org/A349500
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401027
-- Original proof: https://github.com/lefttosolve2/open-math-agents/pull/403522

-- Sum over exponents 0, 1, 2 directly, then exclude the possible quotients.
private lemma card_divisors_prime_sq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).divisors.card = 3 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma sum_divisors_prime_sq {p : ℕ} (hp : p.Prime) :
    (p ^ 2).divisors.sum (fun d => d) = 1 + p + p ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [Finset.sum_range_succ, pow_zero, pow_one]

private lemma not_dvd_three_mul_sq {p : ℕ} (hp : 2 ≤ p) :
    ¬ (1 + p + p ^ 2 ∣ p ^ 2 * 3) := by
  rintro ⟨k, hk⟩
  rcases k with _ | _ | _ | k
  · nlinarith
  · nlinarith
  · by_cases hp2 : p = 2
    · subst p
      norm_num at hk
    · have hp3 : 3 ≤ p := by omega
      nlinarith
  · nlinarith

theorem OMA.solution : OMA.R_oeis_a349500_c2_R1.H2 := by
  intro p hp hHarm
  have hdiv : (p ^ 2).divisors.sum (fun d => d) ∣ p ^ 2 * (p ^ 2).divisors.card :=
    hHarm.2
  rw [sum_divisors_prime_sq hp, card_divisors_prime_sq hp] at hdiv
  exact not_dvd_three_mul_sq hp.two_le hdiv
