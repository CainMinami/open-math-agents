import OMAReductions.R_oeis_a265482_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Linearize powers of both golden-ratio roots using consecutive Fibonacci numbers. -/

private lemma fibLinear265 {R : Type*} [CommRing R] (x : R) (hx : x ^ 2 = x + 1) (n : ℕ) :
    x ^ n = (Nat.fib n : R) * (x - 1) + Nat.fib (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two, Nat.cast_add]
    linear_combination (Nat.fib n : R) * hx

theorem OMA.solution : OMA.R_oeis_a265482_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro p n x hx ho hp
  have hy : (1 - x) ^ 2 = (1 - x) + 1 := by linear_combination hx
  have hm : (1 - x) ^ n = -1 := by
    calc
      _ = x ^ n * (1 - x) ^ n := by rw [hp, one_mul]
      _ = (-1 : ZMod p) ^ n := by
        rw [← mul_pow, show x * (1 - x) = -1 by linear_combination -hx]
      _ = -1 := by rw [ho.neg_pow, one_pow]
  rw [fibLinear265 x hx] at hp
  rw [fibLinear265 _ hy] at hm
  have hdet : (2 * x - 1) * (Nat.fib (n + 1) : ZMod p) = 1 := by
    linear_combination x * hp + (x - 1) * hm
  linear_combination (2 * x - 1) * hdet - 4 * (Nat.fib (n + 1) : ZMod p) * hx
