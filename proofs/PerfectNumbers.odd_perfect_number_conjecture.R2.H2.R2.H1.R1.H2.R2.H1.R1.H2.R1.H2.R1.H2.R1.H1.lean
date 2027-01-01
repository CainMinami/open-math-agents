import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

/-!
# Excluding the interval 3700 < D ≤ 7400

For any prime divisor p of D, write D = p^4 * k. The bounds force p < 10
and k < 12. After excluding multiples of 2 and 3, the only pairs (p, k)
are (5, 7) and (5, 11). In both cases k is prime but k^4 does not divide D.
-/

-- Credit: @Qwert-ly

private theorem cofactor_exclusion :
    ∀ p : Fin 10, 5 ≤ p.val → p.val.Prime →
    ∀ k : Fin 12, 3700 < p.val ^ 4 * k.val → p.val ^ 4 * k.val ≤ 7400 →
      ¬ 2 ∣ p.val ^ 4 * k.val → ¬ 3 ∣ p.val ^ 4 * k.val →
      k.val.Prime ∧ ¬ k.val ^ 4 ∣ p.val ^ 4 * k.val := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D hlo hhi hodd h3 hfull
  exfalso
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hpodd := Nat.odd_iff.mp (hodd.of_dvd_nat hpd)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hpd)
    omega
  have hpow := hfull p hp hpd
  have hp10 : p < 10 := by
    apply Nat.lt_of_not_ge
    intro h
    have hle := Nat.le_of_dvd (show 0 < D by omega) hpow
    exact (by decide +kernel : ¬ (10 : ℕ) ^ 4 ≤ 7400)
      ((Nat.pow_le_pow_left h 4).trans (hle.trans hhi))
  obtain ⟨k, rfl⟩ := hpow
  have hk12 : k < 12 := by
    apply Nat.lt_of_not_ge
    intro h
    exact (by decide +kernel : ¬ (5 : ℕ) ^ 4 * 12 ≤ 7400)
      ((Nat.mul_le_mul (Nat.pow_le_pow_left hp5 4) h).trans hhi)
  obtain ⟨hk, hbad⟩ := cofactor_exclusion ⟨p, hp10⟩ hp5 hp ⟨k, hk12⟩
    hlo hhi hodd.not_two_dvd_nat h3
  exact hbad (hfull k hk (dvd_mul_left k _))
