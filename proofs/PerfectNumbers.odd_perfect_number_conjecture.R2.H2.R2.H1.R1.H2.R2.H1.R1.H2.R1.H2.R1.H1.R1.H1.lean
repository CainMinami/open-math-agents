import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# The band 1850 < D ≤ 2775

Writing D as p⁴ times a cofactor leaves at most eight choices for p and five
for the cofactor. Only 7⁴ survives, and its divisor sum is prime.
-/

-- Credit: @Qwert-ly

open ArithmeticFunction

private theorem checkBand :
    ∀ (p : Fin 8) (k : Fin 5),
      let d := p.val ^ 4 * k.val
      1850 < d → d ≤ 2775 → ¬2 ∣ d → ¬3 ∣ d → d = 2401 := by
  decide +kernel

private theorem onlyCandidate (D : ℕ) (hlo : 1850 < D) (hhi : D ≤ 2775)
    (ho : Odd D) (h3 : ¬3 ∣ D) (hfull : ∀ r : ℕ, r.Prime → r ∣ D → r ^ 4 ∣ D) :
    D = 2401 := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : D ≠ 1)
  have hp5 : 5 ≤ p := by
    have hp2 := hp.two_le
    have hodd := Nat.odd_iff.mp (ho.of_dvd_nat hpd)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hpd)
    omega
  have hd := hfull p hp hpd
  have hp8 : p < 8 := by
    apply Nat.lt_of_not_ge
    intro h
    have hle : 8 ^ 4 ≤ D := (Nat.pow_le_pow_left h 4).trans (Nat.le_of_dvd (by omega) hd)
    exact (by decide : ¬ (8 : ℕ) ^ 4 ≤ 2775) (hle.trans hhi)
  obtain ⟨k, hk⟩ := hd
  subst D
  have hk5 : k < 5 := by
    apply Nat.lt_of_not_ge
    intro h
    have hle := Nat.mul_le_mul (Nat.pow_le_pow_left hp5 4) h
    exact (by decide : ¬ (5 : ℕ) ^ 4 * 5 ≤ 2775) (hle.trans hhi)
  exact checkBand ⟨p, hp8⟩ ⟨k, hk5⟩ hlo hhi ho.not_two_dvd_nat h3

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro D hlo hhi ho h3 hfull
  have hD := onlyCandidate D hlo hhi ho h3 hfull
  subst D
  intro Y hd _ _ hY _
  have hs : sigma 1 2401 = 2801 := by
    have h2401 : (2401 : ℕ) = 7 ^ 4 := by norm_num
    rw [h2401]
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  rw [hs] at hd ⊢
  have hp : Nat.Prime 2801 := by norm_num
  rcases hp.eq_one_or_self_of_dvd Y hd with rfl | rfl
  · rw [sigma_one]
    decide
  · exact ((by decide : ¬ (2801 : ℕ) ^ 2 ∣ 2801) (hY 2801 hp (dvd_refl _)).2.1).elim
