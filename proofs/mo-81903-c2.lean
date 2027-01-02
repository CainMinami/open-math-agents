import OMAStatements.S_mo_81903_c2

open OMA.S_mo_81903_c2

theorem OMA.solution : type_of% @OMA.S_mo_81903_c2.main := by
  intro p q hp _hq _hpq n r hn _hr t
  have hpow (k : ℕ) : p ^ n + q ^ r ∣ p ^ k - 1 ↔ t ∣ k := by
    have h : 1 ≤ p ^ k := pow_pos hp.pos k
    change _ ↔ orderOf (p : ZMod (p ^ n + q ^ r)) ∣ k
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, Nat.cast_pow, Nat.cast_one,
      sub_eq_zero, orderOf_dvd_iff_pow_eq_one]
  ext m
  change (0 < m ∧ n ∣ m ∧ p ^ n + q ^ r ∣ p ^ (2 * m) - 1 ∧ p ^ m < q ^ r) ↔ _
  rw [hpow]
  constructor
  · rintro ⟨hm, hnm, hd, hlt⟩
    have ht := Nat.pos_of_dvd_of_pos hd (by omega)
    have hlarge : m < t := by
      by_contra! hle
      have h₁ := Nat.pow_le_pow_right hp.pos hle
      have h₂ := (hpow t).mpr (dvd_refl t)
      have h₃ : 1 < p ^ t := one_lt_pow₀ hp.one_lt ht.ne'
      have := Nat.le_of_dvd (by omega : 0 < p ^ t - 1) h₂
      omega
    have he : 2 * m = t := by
      have hle := Nat.le_of_dvd (by omega : 0 < 2 * m) hd
      obtain ⟨k, hk⟩ := hd
      by_cases hk' : k ≤ 1
      · have := Nat.mul_le_mul_left t hk'
        omega
      · have := Nat.mul_le_mul_left t (show 2 ≤ k by omega)
        omega
    have hdiv : 2 * n ∣ t := he ▸ Nat.mul_dvd_mul_left 2 hnm
    have hhalf : t / 2 = m := by omega
    rw [if_pos ⟨ht, hdiv, hhalf.symm ▸ hlt⟩, hhalf]
    exact Set.mem_singleton m
  · split
    · rename_i h
      rcases h with ⟨ht, hd, hl⟩
      simp only [Set.mem_singleton_iff]
      rintro rfl
      have he : 2 * (t / 2) = t := Nat.mul_div_cancel' (dvd_trans (dvd_mul_right 2 n) hd)
      refine ⟨by omega, ?_, dvd_of_eq he.symm, hl⟩
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rwa [he]
    · simp
