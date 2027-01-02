import OMAStatements.S_oeis_a203530_c2
import Mathlib.Tactic

open OMA.S_oeis_a203530_c2

private theorem row_append_dvd (x : Nat) (xs ys : List Nat) :
    row x xs ∣ row x (xs ++ ys) := by
  induction xs with
  | nil => simp [row]
  | cons z zs ih =>
    simpa only [List.cons_append, row] using Nat.mul_dvd_mul_left (x + z) ih

theorem OMA.solution : type_of% @OMA.S_oeis_a203530_c2.main := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      constructor <;>
      first
      | rfl
      | norm_num [first, composite, List.range_succ, row, pairs, sf, factorial, Nat.dvd_iff_mod_eq_zero]
  · intro xs ys
    induction xs with
    | nil => simp [pairs]
    | cons x xs ih =>
      simpa only [List.cons_append, pairs] using Nat.mul_dvd_mul (row_append_dvd x xs ys) ih
