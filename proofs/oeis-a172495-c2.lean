import OMAStatements.S_oeis_a172495_c2

open OMA.S_oeis_a172495_c2

private theorem decimal_value (m k : ℕ) :
    (appendBlocks m k : ℚ) / 10 ^ places k =
      (m : ℚ) + ∑ i ∈ Finset.range k, ((i + 1 : ℕ) : ℚ) / 10 ^ places (i + 1) := by
  induction k with
  | zero => simp [appendBlocks, places]
  | succ k ih =>
    have step : places (k + 1) = places k + (Nat.digits 10 (k + 1)).length := by
      simp only [places, Finset.sum_range_succ]
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, appendBlocks, step, pow_add]
    push_cast
    field_simp

theorem OMA.solution : type_of% @OMA.S_oeis_a172495_c2.main := by
  intro n _
  unfold den A078257
  rw [decimal_value]
  simp
