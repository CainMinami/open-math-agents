import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
`600 < u ≤ 1200` and `v < u` give `u + v ≤ 2399`, with `u + v = s ^ r`, `s ≥ 3`, `r` prime,
`r ≥ 7`.  `3 ^ 8 = 6561 > 2399` forces `r ≤ 7`, so `r = 7`; `4 ^ 7 = 16384 > 2399` forces
`s ≤ 3`, so `s = 3` and `u + v = 2187`, whence `v ≤ 1093`.  Then the equation
`4 * t ^ r + s ^ (4 * r) = 5 * (u ^ 2 + v ^ 2) ^ 2` is impossible: its left side is at least
`4 * 61 ^ 7 + 3 ^ 28 = 35447763799045`, its right side at most
`5 * (1200 ^ 2 + 1093 ^ 2) ^ 2 = 34706876766005`.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u v r s t h600 h1200 hv0 hvu hcop hrp hr7 h5uv h5s h5t hsum hs3 ht61 ht10 ht2
    hcus hvcs hcst hq htlt hle hEq h2s h3s
  have hsum_le : s ^ r ≤ 2399 := by omega
  have hrle : r ≤ 7 := by
    by_contra hcon
    have h8 : 8 ≤ r := by omega
    have h1 : s ^ 8 ≤ s ^ r := pow_le_pow_right₀ (by omega : 1 ≤ s) h8
    have h2 : (3 : ℕ) ^ 8 ≤ s ^ 8 := pow_le_pow_left₀ (Nat.zero_le 3) hs3 8
    norm_num at h1 h2
    omega
  have hr : r = 7 := by omega
  rw [hr] at hsum_le
  have hsle : s ≤ 3 := by
    by_contra hcon
    have h4 : 4 ≤ s := by omega
    have h2 : (4 : ℕ) ^ 7 ≤ s ^ 7 := pow_le_pow_left₀ (Nat.zero_le 4) h4 7
    norm_num at h2
    omega
  have hs : s = 3 := by omega
  have huv : u + v = 2187 := by
    rw [hsum, hr, hs]
    norm_num
  have hv1093 : v ≤ 1093 := by omega
  have hEq' : 4 * t ^ 7 + 3 ^ 28 = 5 * (u ^ 2 + v ^ 2) ^ 2 := by
    rw [hr, hs] at hEq
    norm_num at hEq ⊢
    exact hEq
  have hL : 35447763799045 ≤ 4 * t ^ 7 + 3 ^ 28 := by
    have h1 : (61 : ℕ) ^ 7 ≤ t ^ 7 := pow_le_pow_left₀ (Nat.zero_le 61) ht61 7
    norm_num at h1 ⊢
    omega
  have hR : 5 * (u ^ 2 + v ^ 2) ^ 2 ≤ 34706876766005 := by
    have h1 : u ^ 2 ≤ 1200 ^ 2 := pow_le_pow_left₀ (Nat.zero_le u) h1200 2
    have h2 : v ^ 2 ≤ 1093 ^ 2 := pow_le_pow_left₀ (Nat.zero_le v) hv1093 2
    have h3 : u ^ 2 + v ^ 2 ≤ 1200 ^ 2 + 1093 ^ 2 := by omega
    have h4 : (u ^ 2 + v ^ 2) ^ 2 ≤ (1200 ^ 2 + 1093 ^ 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.zero_le _) h3 2
    norm_num at h4 ⊢
    omega
  exfalso
  omega
