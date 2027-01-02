import OMAStatements.S_mo_203435_c2

theorem OMA.solution : type_of% @OMA.S_mo_203435_c2.main := by
  intro x y z
  constructor
  · intro h
    by_cases hx : x + 2 = 0
    · left
      have ex : x = -2 := by omega
      rw [ex] at h
      exact ⟨ex, by nlinarith [sq_nonneg z], by nlinarith [sq_nonneg y]⟩
    right
    let g : ℤ := Int.gcd y z
    let k : ℤ := Int.gcd (x + 2) g
    have kg : k ∣ g := Int.gcd_dvd_right _ _
    obtain ⟨c, hc⟩ : k ∣ x + 2 := Int.gcd_dvd_left _ _
    obtain ⟨a, ha⟩ : k ∣ y := kg.trans (Int.gcd_dvd_left y z)
    obtain ⟨b, hb⟩ : k ∣ z := kg.trans (Int.gcd_dvd_right y z)
    rw [hc] at hx
    obtain ⟨hk, hcn⟩ := mul_ne_zero_iff.mp hx
    refine ⟨c, a, b, hcn, ?_, ?_⟩
    · intro t tc ta tb
      have pt : k * t ∣ k := by
        apply Int.dvd_coe_gcd
        · rw [hc]
          exact mul_dvd_mul_left k tc
        · apply Int.dvd_coe_gcd
          · rw [ha]
            exact mul_dvd_mul_left k ta
          · rw [hb]
            exact mul_dvd_mul_left k tb
      exact (mul_dvd_mul_iff_left hk).mp (by simpa only [mul_one] using pt)
    · have ex : x = k * c - 2 := by omega
      rw [ex, ha, hb] at h
      let D := c ^ 2 - 8 * a ^ 2 - 13 * b ^ 2
      have hd : 4 * c = D * k := by
        apply mul_left_cancel₀ hk
        dsimp [D]
        linear_combination -h
      have hn : D ≠ 0 := by
        intro he
        rw [he, zero_mul] at hd
        exact hcn (by omega)
      refine ⟨hn, ⟨k, hd⟩, ?_⟩
      dsimp only
      rw [Int.ediv_eq_of_eq_mul_right hn hd]
      exact ⟨ex, ha, hb⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨c, a, b, _, _, _, hd, rfl, rfl, rfl⟩)
    · norm_num
    · linear_combination (4 * c / (c ^ 2 - 8 * a ^ 2 - 13 * b ^ 2)) *
        Int.ediv_mul_cancel hd
