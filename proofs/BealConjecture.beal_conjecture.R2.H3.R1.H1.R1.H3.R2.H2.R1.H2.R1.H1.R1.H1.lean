import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
Put N = 2^t.  From d + p * a^2 = N and 0 < a we get N >= d + 1, so
u^2 + d^p = N^p >= (d+1)^p >= d^p + d^(p-1), hence u^2 >= d^(p-1).
But d >= 7 and p >= 17 give d^(p-1) >= 7^16 > 450^2 >= u^2.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro u d p t a z hlo hhi huodd hd8 hd7 hcop hp hp17 hp8 ht5 htodd ha hz haodd hzodd
    hac hzc hd heq h3 h5 h11 h13 h19 h29 hquad h3u hpar hn
  have hN : d + 1 ≤ 2 ^ t := by
    have hpa : 1 ≤ p * a ^ 2 := Nat.mul_pos (by omega) (pow_pos ha 2)
    omega
  have hpow : (d + 1) ^ p ≤ (2 ^ t) ^ p := Nat.pow_le_pow_left hN p
  have hsplit : d ^ p + d ^ (p - 1) ≤ (d + 1) ^ p := by
    obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by omega⟩
    have h1 : d ^ n ≤ (d + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ d) n
    calc d ^ (n + 1) + d ^ n = d ^ n * (d + 1) := by rw [pow_succ]; ring
      _ ≤ (d + 1) ^ n * (d + 1) := Nat.mul_le_mul_right _ h1
      _ = (d + 1) ^ (n + 1) := by rw [pow_succ]
  have hlin : u ^ 2 + d ^ p = (2 ^ t) ^ p := by
    rw [hn, ← pow_mul, Nat.mul_comm]
  have hge : d ^ (p - 1) ≤ u ^ 2 := by
    have h1 : d ^ p + d ^ (p - 1) ≤ u ^ 2 + d ^ p := by
      calc d ^ p + d ^ (p - 1) ≤ (d + 1) ^ p := hsplit
        _ ≤ (2 ^ t) ^ p := hpow
        _ = u ^ 2 + d ^ p := hlin.symm
    omega
  have h7 : 7 ^ 16 ≤ d ^ (p - 1) := by
    have hp1 : 16 ≤ p - 1 := by omega
    calc 7 ^ 16 ≤ 7 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) hp1
      _ ≤ d ^ (p - 1) := Nat.pow_le_pow_left hd7 _
  have hu : u ^ 2 ≤ 202500 := by
    have h1 : u ^ 2 ≤ 450 ^ 2 := Nat.pow_le_pow_left hhi 2
    norm_num at h1 ⊢
    exact h1
  have hbig : (202500 : ℕ) < 7 ^ 16 := by norm_num
  omega
