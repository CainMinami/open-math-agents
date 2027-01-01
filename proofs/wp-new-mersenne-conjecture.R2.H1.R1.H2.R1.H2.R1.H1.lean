import OMAReductions.R_wp_new_mersenne_conjecture_R2_H1_R1_H2_R1_H2_R1

/-!
The only `p` in (600, 1200] of the form `2^k±1` or `4^k±3` are 1021, 1023, 1025, 1027; three of
them are composite, so `p = 1021`. There `r = 40841 ∣ 2^1021 - 1` and `s = 10211 ∣ 2^1021 + 1`
are prime and their squares lie far below `2^1021 - 1`. (The hypothesis `∃ q` is not needed; it is
satisfiable for `p = 1021`, e.g. by `q = 40841`.)
-/

theorem OMA.solution : OMA.R_wp_new_mersenne_conjecture_R2_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_new_mersenne_conjecture_R2_H1_R1_H2_R1_H2_R1.H1
  intro p hlo hhi hp _h5 hform _hq
  unfold OMA.S_wp_new_mersenne_conjecture.OfMersenneLikeForm at hform
  have hform' : p = 1021 ∨ p = 1023 ∨ p = 1025 ∨ p = 1027 := by
    obtain ⟨k, hk | hk | hk | hk⟩ := hform
    · -- p = 2^k + 1
      have hk10 : k = 10 := by
        rcases lt_trichotomy k 10 with h | h | h
        · have hle : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h9 : 2 ^ 9 = 512 := by norm_num
          omega
        · exact h
        · have hge : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h11 : 2 ^ 11 = 2048 := by norm_num
          omega
      subst hk10
      have hE : 2 ^ 10 + 1 = 1025 := by norm_num
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · -- p + 1 = 2^k
      have hk10 : k = 10 := by
        rcases lt_trichotomy k 10 with h | h | h
        · have hle : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h9 : 2 ^ 9 = 512 := by norm_num
          omega
        · exact h
        · have hge : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h11 : 2 ^ 11 = 2048 := by norm_num
          omega
      subst hk10
      have hE : 2 ^ 10 = 1023 + 1 := by norm_num
      exact Or.inr (Or.inl (by omega))
    · -- p = 4^k + 3
      have hk5 : k = 5 := by
        rcases lt_trichotomy k 5 with h | h | h
        · have hle : 4 ^ k ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4 : 4 ^ 4 = 256 := by norm_num
          omega
        · exact h
        · have hge : 4 ^ 6 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h6 : 4 ^ 6 = 4096 := by norm_num
          omega
      subst hk5
      have hE : 4 ^ 5 + 3 = 1027 := by norm_num
      exact Or.inr (Or.inr (Or.inr (by omega)))
    · -- p + 3 = 4^k
      have hk5 : k = 5 := by
        rcases lt_trichotomy k 5 with h | h | h
        · have hle : 4 ^ k ≤ 4 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4 : 4 ^ 4 = 256 := by norm_num
          omega
        · exact h
        · have hge : 4 ^ 6 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h6 : 4 ^ 6 = 4096 := by norm_num
          omega
      subst hk5
      have hE : 4 ^ 5 = 1021 + 3 := by norm_num
      exact Or.inl (by omega)
  rcases hform' with rfl | rfl | rfl | rfl
  · -- p = 1021: explicit small prime divisors
    refine ⟨⟨40841, by norm_num, by decide +kernel, ?_⟩,
      ⟨10211, by norm_num, by norm_num, by decide +kernel, ?_⟩⟩
    · exact ⟨(2 ^ 1021 - 1) / 40841, by decide +kernel⟩
    · exact ⟨(2 ^ 1021 + 1) / 10211, by decide +kernel⟩
  · -- p = 1023 = 3 · 341
    exact absurd hp (by norm_num)
  · -- p = 1025 = 5 · 205
    exact absurd hp (by norm_num)
  · -- p = 1027 = 13 · 79
    exact absurd hp (by norm_num)
