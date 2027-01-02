import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
-- Credit: @Qwert-ly

open ArithmeticFunction

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro D hlo hhi hodd h3 hfour _ q hq hmod hdvd
  exfalso
  obtain ⟨r, hr, hrD⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hr4 := hfour r hr hrD
  have hrhi : r < 8 := by
    by_contra! h
    have hbound : 8 ^ 4 ≤ D :=
      (Nat.pow_le_pow_left h 4).trans (Nat.le_of_dvd (by omega) hr4)
    norm_num at hbound
    omega
  obtain ⟨k, hk⟩ := hodd
  have hr57 : r = 5 ∨ r = 7 := by
    have hrlo := hr.two_le
    interval_cases r
    · obtain ⟨m, hm⟩ := hrD
      omega
    · exact (h3 hrD).elim
    · norm_num at hr
    · exact Or.inl rfl
    · norm_num at hr
    · exact Or.inr rfl
  have hD : D = 2401 := by
    rcases hr57 with rfl | rfl
    · norm_num at hr4
      obtain ⟨m, hm⟩ := hr4
      have hm34 : m = 3 ∨ m = 4 := by omega
      rcases hm34 with rfl | rfl
      · exact (h3 ⟨625, by omega⟩).elim
      · omega
    · norm_num at hr4
      obtain ⟨m, hm⟩ := hr4
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h
          simp at hm
          clear h3 hfour hq hmod hdvd hr hk hrD
          omega
        · exact h
      have hm1 : m < 2 := by
        by_contra h2
        have h2' : 2 ≤ m := Nat.le_of_not_lt h2
        have hle : 2401 * 2 ≤ 2401 * m := Nat.mul_le_mul_left 2401 h2'
        rw [← hm] at hle
        norm_num at hle
        clear h3 hfour hq hmod hdvd hr hk hrD hm hlo
        omega
      have hm_eq : m = 1 := by
        clear hm h3 hfour hq hmod hdvd hr hk hrD hlo hhi
        omega
      rw [hm, hm_eq, mul_one]
  have hsum : sigma 1 D = 2801 := by
    rw [hD]
    have h74 : (2401 : ℕ) = 7 ^ 4 := by norm_num
    rw [h74, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num [Finset.sum_range_succ]
  rw [hsum] at hdvd
  have hp : Nat.Prime 2801 := by norm_num
  have heq := ((Nat.dvd_prime hp).mp hdvd).resolve_left hq.ne_one
  rw [heq] at hmod
  norm_num at hmod
