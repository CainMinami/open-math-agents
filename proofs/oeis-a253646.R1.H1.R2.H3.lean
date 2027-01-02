import OMAReductions.R_oeis_a253646_R1_H1_R2
import Mathlib

/-! Write n as five times an odd number and use its fourth power modulo sixteen. -/

theorem OMA.solution : OMA.R_oeis_a253646_R1_H1_R2.H3 := by
  intro n hn
  let q := n / 10
  have he : n = 5 * (2 * q + 1) := by dsimp [q]; omega
  have hodd : (2 * q + 1) ^ 4 ≡ 1 [MOD 16] := by
    change (2 * q + 1) ^ 4 % 16 = 1
    rw [Nat.pow_mod, Nat.add_mod, Nat.mul_mod]
    have hlt := Nat.mod_lt q (by decide : 0 < 16)
    generalize q % 16 = r at hlt ⊢
    interval_cases r <;> decide
  rw [he, mul_pow]
  exact hodd.mul_left' 625
