import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
-- Credit: @Qwert-ly

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro D hlo hhi hodd h3 hfour hsq
  exfalso
  obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd (show D ≠ 1 by omega)
  have hpow := hfour r hr hdvd
  have hle : r ^ 4 ≤ D := Nat.le_of_dvd (by omega) hpow
  have hrlt : r < 8 := by
    by_contra! h
    have hbound : 8 ^ 4 ≤ D := (Nat.pow_le_pow_left h 4).trans hle
    norm_num at hbound
    omega
  obtain ⟨k, hk⟩ := hodd
  have hr57 : r = 5 ∨ r = 7 := by
    have hrlo : 2 ≤ r := hr.two_le
    interval_cases r
    · obtain ⟨m, hm⟩ := hdvd
      omega
    · exact (h3 hdvd).elim
    · norm_num at hr
    · exact Or.inl rfl
    · norm_num at hr
    · exact Or.inr rfl
  have hD : D = 3125 := by
    rcases hr57 with rfl | rfl
    · norm_num at hpow
      obtain ⟨m, hm⟩ := hpow
      omega
    · norm_num at hpow
      obtain ⟨m, hm⟩ := hpow
      have hm_ge : 1 ≤ m := by
        by_contra h0
        have h0' : m = 0 := by
          clear hm h3 hfour hsq hdvd hr hk hle hrlt hlo hhi
          omega
        subst h0'
        simp at hm
        clear h3 hfour hsq hdvd hr hk hle hrlt
        omega
      have hm_le : m ≤ 1 := by
        by_contra h2
        have h2' : 2 ≤ m := by omega
        have hle2 : 2401 * 2 ≤ 2401 * m := Nat.mul_le_mul_left 2401 h2'
        rw [← hm] at hle2
        norm_num at hle2
        clear hm h3 hfour hsq hdvd hr hk hle hrlt hlo
        omega
      have hm_eq : m = 1 := by
        clear hm h3 hfour hsq hdvd hr hk hle hrlt hlo hhi
        omega
      have hval : D = 2401 := by
        rw [hm, hm_eq, mul_one]
      omega
  obtain ⟨a, ha⟩ := hsq
  by_cases h : a ≤ 55
  · have : a * a ≤ 55 * 55 := Nat.mul_le_mul h h
    omega
  · have h56 : 56 ≤ a := by omega
    have : 56 * 56 ≤ a * a := Nat.mul_le_mul h56 h56
    omega
