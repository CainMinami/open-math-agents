import OMAReductions.R_OeisA108301_conjecture_R1
import Mathlib
-- Credit: @MBimrose
-- Credit: numbers modulo 9, digit-sum congruence.

theorem OMA.solution : OMA.R_OeisA108301_conjecture_R1.H2 := by
  intro n hn
  have h6 : 2 ^ n % 6 = 2 ∨ 2 ^ n % 6 = 4 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k _ ih => omega
  have h9 : 2 ^ 2 ^ n % 9 = 4 ∨ 2 ^ 2 ^ n % 9 = 7 := by
    rw [← Nat.div_add_mod (2 ^ n) 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    rcases h6 with h | h <;> simp [h]
  have := Nat.modEq_nine_digits_sum (2 ^ 2 ^ n + 1)
  unfold Nat.ModEq at this
  change 2 ≤ (Nat.digits 10 (2 ^ 2 ^ n + 1)).sum
  omega
