import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1

/-!
# The band 2775 < D ≤ 3700

For each eligible square root, the fourth power of its least prime factor
fails to divide the square.
-/

-- Credit: @Qwert-ly

private theorem checkBand :
    ∀ n : Fin 61,
      let d := n.val * n.val
      2775 < d → ¬2 ∣ d → ¬3 ∣ d → ¬n.val.minFac ^ 4 ∣ d := by
  decide +kernel

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro D hlo hhi ho h3 hfull hsq
  obtain ⟨n, rfl⟩ := hsq
  have hn : n < 61 := by
    apply Nat.lt_of_not_ge
    intro h
    exact (by decide : ¬ (61 : ℕ) * 61 ≤ 3700) ((Nat.mul_le_mul h h).trans hhi)
  have hne : n ≠ 1 := by
    rintro rfl
    norm_num at hlo
  have hpow := hfull n.minFac (Nat.minFac_prime hne) (dvd_mul_of_dvd_left (Nat.minFac_dvd n) n)
  exact (checkBand ⟨n, hn⟩ hlo ho.not_two_dvd_nat h3 hpow).elim
