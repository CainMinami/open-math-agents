import OMAStatements.S_oeis_a342369_c2
import Mathlib.Init

open OMA.S_oeis_a342369_c2

private theorem fiber (m n : Nat) : step m = n ↔ m = a n ∨ m = 2*n := by
  unfold step a
  split <;> split <;> omega

private theorem rightInverse (n : Nat) : step (a n) = n :=
  (fiber (a n) n).mpr (Or.inl rfl)

theorem OMA.solution : type_of% @OMA.S_oeis_a342369_c2.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n
    refine ⟨rightInverse n,?_⟩
    intro m hm
    rcases (fiber m n).mp hm with rfl|rfl
    · exact Nat.le_refl _
    · unfold a
      split <;> omega
  · intro n k h
    have hh := congrArg step h
    rw [rightInverse,rightInverse] at hh
    exact hh
  · intro m
    constructor
    · rintro ⟨n,rfl⟩
      unfold a
      split <;> omega
    · intro h
      refine ⟨step m,?_⟩
      unfold a step
      split <;> split <;> omega
  · intro m k
    induction k with
    | zero => intro n; rfl
    | succ k ih =>
      intro n
      rw [run,backward,fiber,ih,ih]
