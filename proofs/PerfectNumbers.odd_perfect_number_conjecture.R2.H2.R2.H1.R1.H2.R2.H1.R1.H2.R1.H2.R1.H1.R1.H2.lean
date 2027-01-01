import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Exclusion for 2775 < D ≤ 3700

Write D as the fourth power of its least prime factor times a cofactor.
The bounds leave only 3125, whose divisor sum forces 3 to divide Y.
-/

-- Credit: @Qwert-ly

open ArithmeticFunction

private theorem fourthPowerBand :
    ∀ p : Fin 8, ∀ k : Fin 6, 5 ≤ p.val →
      2775 < p.val ^ 4 * k.val → p.val ^ 4 * k.val ≤ 3700 →
      p.val ^ 4 * k.val = 3125 := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro D hlo hhi hodd hthree hfull
  have hD : D = 3125 := by
    have hp := Nat.minFac_prime (show D ≠ 1 by omega)
    have hd := Nat.minFac_dvd D
    have h5 : 5 ≤ D.minFac := by
      have hpar := Nat.odd_iff.mp (hodd.of_dvd_nat hd)
      have hne : D.minFac ≠ 3 := fun e => hthree (e ▸ hd)
      have h2 := hp.two_le
      omega
    have hpow := hfull _ hp hd
    have h8 : D.minFac < 8 := by
      by_contra! h
      have hle : 8 ^ 4 ≤ 3700 :=
        (Nat.pow_le_pow_left h 4).trans ((Nat.le_of_dvd (by omega) hpow).trans hhi)
      exact (by decide : ¬ (8 : ℕ) ^ 4 ≤ 3700) hle
    obtain ⟨k, hk⟩ := hpow
    have hb : 2775 < D.minFac ^ 4 * k ∧ D.minFac ^ 4 * k ≤ 3700 := by
      rw [← hk]
      exact ⟨hlo, hhi⟩
    have h6 : k < 6 := by
      have hle : 625 * k ≤ 3700 :=
        (Nat.mul_le_mul_right k (Nat.pow_le_pow_left h5 4)).trans hb.2
      omega
    exact hk.trans (fourthPowerBand ⟨D.minFac, h8⟩ ⟨k, h6⟩ h5 hb.1 hb.2)
  intro Y _ _ _ hY _ heq
  have hs : sigma 1 3125 = 3906 := by
    have h3125 : (3125 : ℕ) = 5 ^ 5 := by norm_num
    rw [h3125]
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
    norm_num [Finset.sum_range_succ]
  rw [hD, hs] at heq
  have hd : 3 ∣ 2 * 3125 * Y := by
    rw [← heq]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ 3906) _
  have hdY : 3 ∣ Y := (Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)
  exact (by decide : (3 : ℕ) % 3 ≠ 2) (hY 3 Nat.prime_three hdY).1
