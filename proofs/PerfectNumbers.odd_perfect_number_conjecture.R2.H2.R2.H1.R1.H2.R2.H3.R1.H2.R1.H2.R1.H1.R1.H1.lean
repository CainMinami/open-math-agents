import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# The band 1850 < D ≤ 2775

Testing the fourth power of the least prime factor of the square root
leaves only 49². Its divisor sum is prime.
-/

-- Credit: @Qwert-ly

open ArithmeticFunction

private theorem checkBand :
    ∀ n : Fin 53,
      let d := n.val * n.val
      1850 < d → ¬2 ∣ d → ¬3 ∣ d → n.val.minFac ^ 4 ∣ d → d = 2401 := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro D hlo hhi ho h3 hfull hsq s hs _ _ hd
  obtain ⟨n, rfl⟩ := hsq
  have hn : n < 53 := by
    apply Nat.lt_of_not_ge
    intro h
    exact (by decide : ¬ (53 : ℕ) * 53 ≤ 2775) ((Nat.mul_le_mul h h).trans hhi)
  have hne : n ≠ 1 := by
    rintro rfl
    norm_num at hlo
  have hpow := hfull n.minFac (Nat.minFac_prime hne) (dvd_mul_of_dvd_left (Nat.minFac_dvd n) n)
  have hD : n * n = 2401 := checkBand ⟨n, hn⟩ hlo ho.not_two_dvd_nat h3 hpow
  have hσ : sigma 1 2401 = 2801 := by
    rw [show (2401 : ℕ) = 7 ^ 4 by norm_num]
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  rw [hD, hσ] at hd
  have hp : Nat.Prime 2801 := by norm_num
  have hsd := dvd_trans (dvd_pow_self s (by decide : 2 ≠ 0)) hd
  have heq := (hp.eq_one_or_self_of_dvd s hsd).resolve_left hs.ne_one
  rw [heq] at hd
  exact ((by decide : ¬ (2801 : ℕ) ^ 2 ∣ 2801) hd).elim
