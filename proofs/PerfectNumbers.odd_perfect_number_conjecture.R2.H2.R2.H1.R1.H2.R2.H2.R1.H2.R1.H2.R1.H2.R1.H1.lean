import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro D hlo hhi hodd hthree hpow
  exfalso
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hr4 := hpow r hr hdvd
  have hrlt : r < 11 := by
    by_contra! h
    have hbound : 11 ^ 4 ≤ D :=
      (Nat.pow_le_pow_left h 4).trans (Nat.le_of_dvd (by omega) hr4)
    norm_num at hbound
    omega
  have hr57 : r = 5 ∨ r = 7 := by
    have hrlo : 2 ≤ r := hr.two_le
    interval_cases r
    · obtain ⟨m, hm⟩ := hdvd
      omega
    · exact (hthree hdvd).elim
    · norm_num at hr
    · exact Or.inl rfl
    · norm_num at hr
    · exact Or.inr rfl
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
  have hD : D = 4375 ∨ D = 6875 := by
    rcases hr57 with rfl | rfl
    · norm_num at hr4
      obtain ⟨m, hm⟩ := hr4
      have hm7911 : m = 7 ∨ m = 9 ∨ m = 11 := by
        clear hpow hdvd hr
        have hm_lo : 6 ≤ m := by omega
        have hm_hi : m ≤ 11 := by omega
        interval_cases m
        · norm_num at hm; omega
        · exact Or.inl rfl
        · norm_num at hm; omega
        · exfalso; apply hthree; rw [hm]; norm_num
        · norm_num at hm; omega
        · exact Or.inr (Or.inr rfl)
      rcases hm7911 with rfl | rfl | rfl
      · exact Or.inl (by rw [hm])
      · exact (hthree (by rw [hm]; norm_num)).elim
      · exact Or.inr (by rw [hm])
    · norm_num at hr4
      obtain ⟨m, hm⟩ := hr4
      have hm3 : m = 3 := by
        clear hpow hdvd hr
        have hm_lo : 2 ≤ m := by omega
        have hm_hi : m ≤ 3 := by omega
        interval_cases m
        · norm_num at hm; omega
        · rfl
      subst hm3
      exact (hthree (by rw [hm]; norm_num)).elim
  rcases hD with rfl | rfl
  · have h7 := hpow 7 (by norm_num) (by norm_num)
    norm_num at h7
  · have h11 := hpow 11 (by norm_num) (by norm_num)
    norm_num at h11
