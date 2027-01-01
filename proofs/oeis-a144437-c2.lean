import OMAStatements.S_oeis_a144437_c2

open OMA.S_oeis_a144437_c2

private theorem flank (m k : ℕ) (hk : m ≤ k)
    (h : k+1 = 2*m ∨ k = 2*m+1) : hydrogen m k = k^2 - m^2 := by
  have hc : Nat.Coprime m k := by
    let d := Nat.gcd m k
    have dm : d ∣ 2*m := dvd_mul_of_dvd_right (Nat.gcd_dvd_left m k) _
    have dk : d ∣ k := Nat.gcd_dvd_right m k
    apply Nat.eq_one_of_dvd_one
    rcases h with h | h
    · rw [← h] at dm
      exact (Nat.dvd_add_iff_right dk).mpr dm
    · rw [h] at dk
      exact (Nat.dvd_add_iff_right dm).mpr dk
  have cp : Nat.Coprime (m^2) (k^2) := (hc.pow_left 2).pow_right 2
  have he : k^2 - m^2 + m^2 = k^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left hk _)
  have hp : Nat.Coprime (k^2 - m^2) (m^2 * k^2) := by
    apply Nat.Coprime.mul_right
    · apply Nat.eq_one_of_dvd_one
      have hd := Nat.gcd_dvd_right (k^2-m^2) (m^2)
      have ht := dvd_add (Nat.gcd_dvd_left _ _) hd
      rw [he] at ht
      exact cp.gcd_eq_one ▸ Nat.dvd_gcd hd ht
    · apply Nat.eq_one_of_dvd_one
      have hd := Nat.gcd_dvd_right (k^2-m^2) (k^2)
      have ht : Nat.gcd (k^2-m^2) (k^2) ∣ m^2 := by
        apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_left (k^2-m^2) (k^2))).mpr
        rw [he]
        exact hd
      exact cp.gcd_eq_one ▸ Nat.dvd_gcd ht hd
  unfold hydrogen
  rw [hp.gcd_eq_one, Nat.div_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a144437_c2.main := by
  intro m hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold hydrogen a
    rw [show (2*m)^2 - m^2 = m^2*3 by
          apply Nat.sub_eq_of_eq_add
          ring, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ (by positivity)]
    split_ifs with h
    · have hd : 3 ∣ m := Nat.dvd_of_mod_eq_zero h
      rw [Nat.gcd_eq_left (dvd_pow (dvd_mul_of_dvd_right hd 2) (by decide : 2 ≠ 0))]
    · have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
        (show ¬ 3 ∣ m from fun hd => h (Nat.mod_eq_zero_of_dvd hd))
      rw [(((show Nat.Coprime 3 2 by decide).mul_right hc).pow_right 2).gcd_eq_one]
  · rw [flank m _ (by omega) (Or.inl (by omega))]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [show 2*n.succ-1 = 2*n+1 by omega, Nat.succ_sub_one]
    unfold rhombic
    apply Nat.sub_eq_of_eq_add
    simp only [Nat.succ_eq_add_one]
    ring
  · rw [flank m _ (by omega) (Or.inr rfl)]
    apply Nat.sub_eq_of_eq_add
    ring
  intro k hk
  have hm' : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk' : (0 : ℚ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold energy
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have t : (k : ℚ)^2 < (2*(m : ℚ))^2 := by exact_mod_cast Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    field_simp
    nlinarith
  · subst k
    push_cast
    field_simp
    ring
  · have t : (2*(m : ℚ))^2 < (k : ℚ)^2 := by exact_mod_cast Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    field_simp
    nlinarith
