import OMAStatements.S_oeis_a375265_c2
import Mathlib.Init

open OMA.S_oeis_a375265_c2

private theorem liftStep (f : Nat → Nat) (n : Nat) (h : reaches f (f n)) :
    reaches f n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,hk⟩

private theorem offThree (n : Nat) (hn : n%3 ≠ 0) :
    reaches a n ↔ reaches collatz n := by
  have same (k : Nat) : walk a n k = walk collatz n k := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      rw [walk, walk, show a n = collatz n by rw [a, if_neg hn]]
      apply ih
      unfold collatz
      split <;> omega
  unfold reaches
  simp only [same]

theorem OMA.solution : type_of% @OMA.S_oeis_a375265_c2.main := by
  constructor
  · constructor
    · intro h n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases h3 : n%3 = 0
        · apply liftStep
          unfold collatz
          split
          · exact ih _ (by omega) (by omega)
          · exact (offThree _ (by omega)).mp (h _ (by omega))
        · exact (offThree n h3).mp (h n hn)
    · intro h n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn
        by_cases h3 : n%3 = 0
        · apply liftStep
          rw [a, if_pos h3]
          exact ih _ (by omega) (by omega)
        · exact (offThree n h3).mpr (h n hn)
  · intro n
    unfold a collatz
    split <;> split <;> split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> try omega
    all_goals split <;> omega
