import OMAStatements.S_oeis_a146955_c2
import Mathlib.Tactic.Ring

open OMA.S_oeis_a146955_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a146955_c2.main := by
  have sumAtOne (n k : Nat) :
      terms n 1 k = 4 * (2 : Int)^k - 4 + 2 * (k : Int) * ((k : Int) + 1) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [terms, one_pow, Nat.cast_succ, pow_succ, ih]
      ring
  intro n hn
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ k =>
    simp only [scaled, show (1 : Int) + 1 = 2 by rfl, Nat.succ_sub_one,
      sumAtOne, Nat.cast_succ, pow_succ]
    ring
