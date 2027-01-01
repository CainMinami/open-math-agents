import OMAReductions.R_oeis_a261437_R1

-- Parameter recovery as outlined by @thatoneguy006.
theorem OMA.solution : OMA.R_oeis_a261437_R1.H4 := by
  intro n hn a b ha hb he
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hd : (n : ℤ) ∣ a := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero, he, sq]
    exact mul_dvd_mul_left _ hb
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := pos_of_mul_pos_right ha hn'.le
  refine ⟨k.toNat,by omega,?_,?_⟩
  · rw [Int.toNat_of_nonneg hk.le, mul_comm]
  · rw [Int.toNat_of_nonneg hk.le]
    apply mul_left_cancel₀ hn'.ne'
    rw [← he]
    ring

