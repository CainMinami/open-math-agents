import OMAStatements.S_oeis_a047618

open OMA.S_oeis_a047618 in
theorem OMA.solution : type_of% @OMA.S_oeis_a047618.main := by
  let p := fun k : ℕ => k % 8 = 0 ∨ k % 8 = 2 ∨ k % 8 = 5
  have count (m : ℕ) : Nat.count p m = (3 * m + 7) / 8 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.count_succ, ih]
      unfold p
      split <;> grind
  have term (n : ℕ) : a n = 8 * (n - 1) / 3 := by
    have h : p (8 * (n - 1) / 3) := by unfold p; grind
    change Nat.nth p (n - 1) = _
    simpa only [count, show (3 * (8 * (n - 1) / 3) + 7) / 8 = n - 1 by omega] using
      Nat.nth_count h
  simp only [term]
  grind
