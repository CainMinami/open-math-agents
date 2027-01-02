import OMAStatements.S_oeis_a181278_c2

open OMA.S_oeis_a181278_c2

private lemma balance (n : ℕ) :
    afterFirst n true false false + afterFirst n false true true =
    afterFirst n false false true + afterFirst n true true false := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [afterFirst, Bool.not_true, Bool.not_false]
    linear_combination 2 * ih

set_option maxHeartbeats 3000000 in
private lemma recSeq (k : ℕ) :
    sequence (k+5) = 4*sequence (k+4) + 4*sequence (k+3) - 16*sequence (k+2) := by
  simp only [OMA.S_oeis_a181278_c2.sequence, beforeFirst, afterFirst, Bool.not_true, Bool.not_false]
  linear_combination 8 * balance k

theorem OMA.solution : type_of% @OMA.S_oeis_a181278_c2.main := by
  refine ⟨?_, by decide, recSeq⟩
  intro n
  by_cases h : n < 5
  · interval_cases n <;> decide
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp [lag, numerator, recSeq k]
  ring
