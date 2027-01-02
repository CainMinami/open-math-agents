import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1
import Mathlib

/-
# The band 75 < u ≤ 150 (bisected H1 of the Beal reduction)

Here N = 2^t = d + p*a^2 with p ≥ 17 and a > 0, so d ≤ N - 1, and t ≥ 5
gives N ≥ 32. If u^2 + d^p = 2^(p*t) = N^p held, then

  u^2 = N^p - d^p ≥ N^p - (N-1)^p ≥ (N-1)^(p-1) ≥ 31^16 > 22500 ≥ u^2,

since u ≤ 150. No number in this band meets all the hypotheses together with
the equality; the contradiction comes from this inequality alone. The
auxiliary lemma `pow_succ_ge` is (d+1)^(k+1) ≥ d^(k+1) + d^k.
-/

private lemma pow_succ_ge (d : ℕ) : ∀ k : ℕ, d ^ (k + 1) + d ^ k ≤ (d + 1) ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := pow_succ_ge d k
    have hL : d ^ (k + 1 + 1) = d ^ (k + 1) * d := pow_succ d (k + 1)
    have hR : (d + 1) ^ (k + 1 + 1) = (d + 1) ^ (k + 1) * (d + 1) :=
      pow_succ (d + 1) (k + 1)
    calc d ^ (k + 1 + 1) + d ^ (k + 1)
        = d ^ (k + 1) * d + d ^ (k + 1) := by rw [hL]
      _ = (d + 1) * d ^ (k + 1) := by ring
      _ ≤ (d + 1) * (d ^ (k + 1) + d ^ k) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ ≤ (d + 1) * (d + 1) ^ (k + 1) := Nat.mul_le_mul_left _ ih
      _ = (d + 1) ^ (k + 1) * (d + 1) := by ring
      _ = (d + 1) ^ (k + 1 + 1) := by rw [hR]

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro u d p t a z hlo hhi _ _ _ _ hp hp17 _ ht5 _ ha _ _ _ _ _ hd _ _ _ _ _ _ _ _ _ _
  intro hEq
  have hdle : d ≤ 2 ^ t - 1 := by
    have hpos : 0 < p * a ^ 2 := Nat.mul_pos (by omega) (pow_pos ha 2)
    omega
  have hNge : 32 ≤ 2 ^ t := by
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ t := pow_le_pow_right' (by norm_num) ht5
  have hu2 : u ^ 2 ≤ 22500 := by
    calc u ^ 2 ≤ 150 ^ 2 := pow_le_pow_left' hhi 2
      _ = 22500 := by norm_num
  have h1 : u ^ 2 + d ^ p = (2 ^ t) ^ p := by
    rw [hEq, mul_comm, pow_mul]
  have hsplit : (2 ^ t - 1) ^ p + (2 ^ t - 1) ^ (p - 1) ≤ (2 ^ t) ^ p := by
    have h := pow_succ_ge (2 ^ t - 1) (p - 1)
    have e1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
    have e2 : 2 ^ t - 1 + 1 = 2 ^ t := by omega
    rwa [e1, e2] at h
  have hdp : d ^ p ≤ (2 ^ t - 1) ^ p := pow_le_pow_left' hdle p
  have hbig : (31 : ℕ) ^ 16 ≤ (2 ^ t - 1) ^ (p - 1) := by
    have hb : 31 ≤ 2 ^ t - 1 := by omega
    have hexp : 16 ≤ p - 1 := by omega
    calc (31 : ℕ) ^ 16 ≤ (2 ^ t - 1) ^ 16 := pow_le_pow_left' hb 16
      _ ≤ (2 ^ t - 1) ^ (p - 1) := pow_le_pow_right' (by omega) hexp
  have hnum : (22500 : ℕ) < 31 ^ 16 := by norm_num
  omega
