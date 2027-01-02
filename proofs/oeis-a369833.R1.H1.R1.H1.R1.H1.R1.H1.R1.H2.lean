import OMAReductions.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_oeis_a369833_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n σ
  have hp (i : ℕ) :
      (Nat.nth Nat.Prime i : ZMod 2) = if i = 0 then 0 else 1 := by
    by_cases hi : i = 0
    · subst i
      rw [Nat.nth_prime_zero_eq_two, if_pos rfl]
      decide
    rw [if_neg hi]
    have hpr := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hn : Nat.nth Nat.Prime i ≠ 2 := by
      rw [← Nat.nth_prime_zero_eq_two]
      exact fun h => hi (Nat.nth_injective Nat.infinite_setOfPred_prime h)
    rw [← ZMod.natCast_mod, hpr.eq_two_or_odd.resolve_left hn, Nat.cast_one]
  dsimp only
  rw [Matrix.permanent, Matrix.det_apply', Int.cast_sum]
  refine sum_congr rfl fun π _ => ?_
  have hsign : ((Equiv.Perm.sign π : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> decide
  rw [hsign, one_mul, Int.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply, Int.cast_natCast]
  apply hp
