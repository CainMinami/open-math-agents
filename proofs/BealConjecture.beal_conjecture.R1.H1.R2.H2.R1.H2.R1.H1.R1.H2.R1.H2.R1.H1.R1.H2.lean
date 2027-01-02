import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

theorem p5_s4_check : ∀ i < 300, (901 + i) % 2 = 1 → (901 + i) % 5 ≠ 0 → ∃ q ∈ [27, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229], 0 < q ∧ ∀ c < q, (4 * c ^ 3 + 78125 * 4 ^ 12) % q ≠ ((901 + i) ^ 2 + (1600 - (901 + i)) ^ 2) ^ 2 % q := by
  decide +kernel

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro u v s t hlo hhi hv hvu hcop h5u h5v hs3 ht1381 htodd ht10 hst hus hvs h5t hprim htlt hcheb hS hnorm hmod40 hmod30 h25 hQ
  have hs4 : s ≤ 4 := by
    by_contra h
    have h5 : 5 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h125 : (5 : ℕ) ^ 3 = 125 := by norm_num
    omega
  have hs : s = 3 ∨ s = 4 := by omega
  rcases hs with rfl | rfl
  · have h675 : (25 : ℕ) * 3 ^ 3 = 675 := by norm_num
    omega
  · have h1600 : (25 : ℕ) * 4 ^ 3 = 1600 := by norm_num
    have hv' : v = 1600 - u := by omega
    subst hv'
    have hu_odd : u % 2 = 1 := by
      by_contra h
      have h2 : u % 2 = 0 := by omega
      have hg := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h2) (by norm_num : 2 ∣ 4)
      rw [Nat.Coprime.gcd_eq_one hus] at hg
      exact absurd hg (by decide)
    have hu5 : u % 5 ≠ 0 := fun h => h5u (Nat.dvd_of_mod_eq_zero h)
    have hc := p5_s4_check (u - 901) (by omega)
    have e2 : 901 + (u - 901) = u := by omega
    rw [e2] at hc
    obtain ⟨q, _hq, hqpos, hall⟩ := hc hu_odd hu5
    exact hall (t % q) (Nat.mod_lt _ hqpos) (by
      rw [← hnorm]
      exact (((Nat.mod_modEq t q).pow 3).mul_left 4).add_right _)
