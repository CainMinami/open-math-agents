import OMAStatements.S_oeis_a216730_c2
import Mathlib.Init

open OMA.S_oeis_a216730_c2

private theorem uniqueStop (w : List Nat) (i j : Nat)
    (hi : stops w i = true) (hj : stops w j = true) : i = j := by
  induction i generalizing w j with
  | zero =>
    have he : curl w = 1 := by simpa [stops] using hi
    cases j with
    | zero => rfl
    | succ j => simp [stops,he] at hj
  | succ i ih =>
    have he : curl w ≠ 1 := by
      intro h
      simp [stops,h] at hi
    cases j with
    | zero => simp [stops,he] at hj
    | succ j =>
      simp only [stops,if_neg he] at hi hj
      exact congrArg Nat.succ (ih _ _ hi hj)

theorem OMA.solution : type_of% @OMA.S_oeis_a216730_c2.main := by
  refine ⟨uniqueStop, ?_, ?_, ?_, ?_⟩
  all_goals unfold shorter
  all_goals decide +kernel
