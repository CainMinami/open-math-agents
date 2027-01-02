import OMAStatements.S_oeis_a338488_c2
import Mathlib.Tactic

open OMA.S_oeis_a338488_c2

private theorem step_comm (a b : Bool) : step a b = step b a := by
  cases a <;> cases b <;> rfl

private theorem changes_snoc (xs : List Int) (x : Int) (a b : Bool) :
    changes a (xs ++ [x]) b =
      changes a xs (decide (0 < x)) + step (decide (0 < x)) b := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, changes, ih, Nat.add_assoc]

private theorem changes_reflect (xs : List Int) (a b : Bool) :
    changes a (xs ++ 2 :: xs.reverse) b =
      changes a xs true + changes b xs true := by
  induction xs generalizing a b with
  | nil =>
    have ht : decide (0 < (2 : Int)) = true := by decide
    simp only [List.reverse_nil, List.nil_append, changes, ht, step_comm true b]
  | cons x xs ih =>
    simp only [List.cons_append, List.reverse_cons, changes]
    rw [show xs ++ 2 :: (xs.reverse ++ [x]) = (xs ++ 2 :: xs.reverse) ++ [x] by
      simp only [List.append_assoc, List.cons_append]]
    rw [changes_snoc, ih, step_comm (decide (0 < x)) b]
    omega

private theorem bounds_of_all (xs : List Int)
    (h : xs.all (fun w => decide (0 ≤ w ∧ w ≤ 1)) = true) :
    ∀ w ∈ xs, 0 ≤ w ∧ w ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all, Bool.and_eq_true] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact of_decide_eq_true h.1
    · exact ih h.2 w hw

theorem OMA.solution : type_of% @OMA.S_oeis_a338488_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro xs
    unfold regions
    rw [changes_reflect]
    omega
  · refine ⟨by decide, by decide, by decide, bounds_of_all _ (by decide), by decide⟩
  · refine ⟨by decide, by decide, by decide, bounds_of_all _ (by decide), by decide⟩
