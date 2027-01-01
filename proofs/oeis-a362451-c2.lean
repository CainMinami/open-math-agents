import OMAStatements.S_oeis_a362451_c2
import Mathlib.Init

open OMA.S_oeis_a362451_c2


private theorem trunc (n : Nat) (xs : List Nat) :
    diff (xs.take (n+1)) = (diff xs).take n := by
  induction n generalizing xs with
  | zero =>
    cases xs <;> simp [diff]
  | succ n ih =>
    match xs with
    | [] => simp [diff]
    | [a] => simp [diff]
    | a :: b :: l =>
      simp only [List.take_succ_cons, diff, List.cons.injEq, true_and]
      simpa only [List.take_succ_cons] using ih (b :: l)

private theorem finiteInput (n : Nat) (xs : List Nat) :
    transform n xs = transform n (xs.take n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [transform, transform, trunc, ← ih]
    cases xs <;> rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a362451_c2.main := by
  refine ⟨finiteInput, ?_⟩
  intro tail
  let a := (List.range 40).map fun i => sigma (i+1)
  have len : a.length = 40 := by simp [a]
  have take : (a ++ tail).take 40 = a := by
    rw [← len, List.take_left]
  change transform 40 (a ++ tail) = firstForty
  rw [finiteInput, take]
  unfold a
  decide +kernel
