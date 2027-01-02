import OMAReductions.R_oeis_a120334_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a120334_R1_H1_R1_H2_R1.H1 := by
  intro p hlo hhi hp hnear _
  rcases hnear with ⟨k, hk, hform⟩
  rcases hform with h | h | h | h
  · have hk9 : k = 9 := by
      have hle : k ≤ 9 := by
        by_contra hlt
        have hk10 : 10 ≤ k := by omega
        have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk10
        have : (2 : ℕ) ^ 10 = 1024 := by decide
        omega
      have hge : 9 ≤ k := by
        by_contra hlt
        have hk8 : k ≤ 8 := by omega
        have hpow : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
        have : (2 : ℕ) ^ 8 = 256 := by decide
        omega
      omega
    subst hk9
    have : (2 : ℕ) ^ 9 = 512 := by decide
    have : p = 513 := by omega
    subst this
    exfalso
    have hd : 3 ∣ 513 := ⟨171, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have heq : 2 ^ k = p + 1 := by omega
    have hk9 : k = 9 := by
      have hle : k ≤ 9 := by
        by_contra hlt
        have hk10 : 10 ≤ k := by omega
        have hpow : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk10
        have : (2 : ℕ) ^ 10 = 1024 := by decide
        omega
      have hge : 9 ≤ k := by
        by_contra hlt
        have hk8 : k ≤ 8 := by omega
        have hpow : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hk8
        have : (2 : ℕ) ^ 8 = 256 := by decide
        omega
      omega
    subst hk9
    have : (2 : ℕ) ^ 9 = 512 := by decide
    have : p = 511 := by omega
    subst this
    exfalso
    have hd : 7 ∣ 511 := ⟨73, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 7 hd with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · have hk4 : k ≤ 4 := by
      by_contra hlt
      have hk5 : 5 ≤ k := by omega
      have hpow : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk5
      have : (4 : ℕ) ^ 5 = 1024 := by decide
      omega
    have hk5 : 5 ≤ k := by
      by_contra hlt
      have : k ≤ 4 := by omega
      have hpow : 4 ^ k ≤ 4 ^ 4 := Nat.pow_le_pow_right (by decide) this
      have : (4 : ℕ) ^ 4 = 256 := by decide
      omega
    omega
  · have hbase : 3 ≤ 4 ^ k := by
      have : (1 : ℕ) ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      omega
    have heq : 4 ^ k = p + 3 := by omega
    have hk4 : k ≤ 4 := by
      by_contra hlt
      have hk5 : 5 ≤ k := by omega
      have hpow : 4 ^ 5 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk5
      have : (4 : ℕ) ^ 5 = 1024 := by decide
      omega
    have hk5 : 5 ≤ k := by
      by_contra hlt
      have : k ≤ 4 := by omega
      have hpow : 4 ^ k ≤ 4 ^ 4 := Nat.pow_le_pow_right (by decide) this
      have : (4 : ℕ) ^ 4 = 256 := by decide
      omega
    omega
