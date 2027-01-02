import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA_beal_key4 : ∀ k < 399, Nat.Coprime (1201 + k) (399 - k) →
    ∃ m ∈ ([7, 9, 13, 19, 27, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241] : List ℕ),
      0 < m ∧ ∀ r < m, (4 * r ^ 3 + 78125 * 4 ^ 12) % m ≠ ((1201 + k) ^ 2 + (399 - k) ^ 2) ^ 2 % m := by
  decide +kernel

theorem OMA_beal_key5 : ∀ k < 838, Nat.Coprime (1563 + k) (1562 - k) →
    ∃ m ∈ ([7, 9, 13, 19, 27, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241] : List ℕ),
      0 < m ∧ ∀ r < m, (4 * r ^ 3 + 78125 * 5 ^ 12) % m ≠ ((1563 + k) ^ 2 + (1562 - k) ^ 2) ^ 2 % m := by
  decide +kernel

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro u v s t hu1 hu2 hv hvu hcop h5u h5v hs3 ht1381 htodd ht10 hst hus hvs h5t hprimes htlt hcheb hsum hnorm hmod40 hmod30 h25 hQ
  have hs216 : ¬ 6 ≤ s := by
    intro h6
    have h216 : 216 ≤ s ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left h6 3)
    omega
  have hs5 : s ≤ 5 := by omega
  have h2 : ∀ m C : ℕ, (4 * t ^ 3 + C) % m = (4 * (t % m) ^ 3 + C) % m := fun m C =>
    ((((Nat.mod_modEq t m).symm).pow 3).mul_left 4).add_right C
  interval_cases s
  · have h' : u + v = 675 := hsum.trans (by norm_num)
    omega
  · have h' : u + v = 1600 := hsum.trans (by norm_num)
    obtain ⟨k, rfl⟩ : ∃ k, u = 1201 + k := ⟨u - 1201, by omega⟩
    obtain rfl : v = 399 - k := by omega
    obtain ⟨m, _, hm0, hr⟩ := OMA_beal_key4 k (by omega) hcop
    exact hr (t % m) (Nat.mod_lt _ hm0) ((h2 m _).symm.trans (congrArg (· % m) hnorm))
  · have h' : u + v = 3125 := hsum.trans (by norm_num)
    obtain ⟨k, rfl⟩ : ∃ k, u = 1563 + k := ⟨u - 1563, by omega⟩
    obtain rfl : v = 1562 - k := by omega
    obtain ⟨m, _, hm0, hr⟩ := OMA_beal_key5 k (by omega) hcop
    exact hr (t % m) (Nat.mod_lt _ hm0) ((h2 m _).symm.trans (congrArg (· % m) hnorm))
