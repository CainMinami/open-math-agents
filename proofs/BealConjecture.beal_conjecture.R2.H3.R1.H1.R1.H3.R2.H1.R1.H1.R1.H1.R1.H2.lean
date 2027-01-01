import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Step H2 of the reduction BealConjecture.beal_conjecture.R2.H3.R1.H1.R1.H3.R2.H1.R1.H1.R1.H1.R1
(band `75 < u ≤ 150`): `u ^ 2 + d ^ p = 2 ^ (p * t)` is impossible.

Assume the equality.  Since `d + a ^ 2 = 2 ^ t`, writing `2 ^ (p * t) = (2 ^ t) ^ p` gives
`u ^ 2 + d ^ p = (d + a ^ 2) ^ p`.  As `a ≥ 1`, `(d + a ^ 2) ^ p ≥ (d + 1) ^ p ≥ d ^ p + d ^ (p - 1)`,
because `(d + 1) ^ p = (d + 1) * (d + 1) ^ (p - 1) ≥ (d + 1) * d ^ (p - 1)`.  Cancelling `d ^ p`
gives `u ^ 2 ≥ d ^ (p - 1) ≥ 7 ^ 36`, while `u ≤ 150` gives `u ^ 2 ≤ 150 ^ 2 = 22500`.  Done.
-/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H3_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro u d p t a hu75 hu150 huodd hd8 hd7 hcop hp hp37 ht3 htodd ha0 haodd hacop hdt hlt
    h3 h5 h11 h13 h19 h29 hsqrt hmod24 hmod16 hEq
  have hpow : 2 ^ (p * t) = (d + a ^ 2) ^ p := by
    rw [mul_comm p t, pow_mul, ← hdt]
  have heq' : u ^ 2 + d ^ p = (d + a ^ 2) ^ p := by rw [hEq, hpow]
  have ha1 : 1 ≤ a ^ 2 := by
    have h : 0 < a ^ 2 := pow_pos ha0 2
    omega
  have hge1 : d + 1 ≤ d + a ^ 2 := by omega
  have hpow_ge : (d + 1) ^ p ≤ (d + a ^ 2) ^ p := Nat.pow_le_pow_left hge1 p
  have hp1 : p = (p - 1) + 1 := by omega
  have hlow : d ^ p + d ^ (p - 1) ≤ (d + 1) ^ p := by
    have h1 : (d + 1) ^ p = (d + 1) ^ (p - 1) * (d + 1) := by
      conv_lhs => rw [hp1]
      rw [pow_succ]
    have h2 : d ^ (p - 1) ≤ (d + 1) ^ (p - 1) := Nat.pow_le_pow_left (by omega) (p - 1)
    have h3 : d ^ p = d * d ^ (p - 1) := by
      conv_lhs => rw [hp1]
      rw [pow_succ]
      ring
    calc d ^ p + d ^ (p - 1) = (d + 1) * d ^ (p - 1) := by rw [h3]; ring
      _ ≤ (d + 1) * (d + 1) ^ (p - 1) := Nat.mul_le_mul_left _ h2
      _ = (d + 1) ^ p := by rw [h1]; ring
  have hsq : d ^ (p - 1) ≤ u ^ 2 := by omega
  have hbig : 7 ^ 36 ≤ d ^ (p - 1) := by
    have h1 : 7 ^ 36 ≤ 7 ^ (p - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 7 ^ (p - 1) ≤ d ^ (p - 1) := Nat.pow_le_pow_left hd7 (p - 1)
    exact h1.trans h2
  have hsmall : u ^ 2 ≤ 150 ^ 2 := Nat.pow_le_pow_left hu150 2
  have hnum : (7 : ℕ) ^ 36 = 2651730845859653471779023381601 := by norm_num
  have h150 : (150 : ℕ) ^ 2 = 22500 := by norm_num
  rw [hnum] at hbig
  rw [h150] at hsmall
  omega
