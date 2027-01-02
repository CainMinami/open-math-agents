import OMAStatements.S_oeis_a160480_c2

open OMA.S_oeis_a160480_c2 Finset

private theorem outside (r m : ℕ) (h : r < m) : beta r m = 0 := by
  induction r generalizing m with
  | zero => cases m with
    | zero => omega
    | succ m => rw [beta]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m => rw [beta, ih (m + 1) (by omega), ih m (by omega), mul_zero, sub_zero]

private theorem stepSum (r : ℕ) : rowSum (r + 1) =
    ((2 * (r : ℤ) + 1)^2 - 1) * rowSum r - (2 * r).factorial := by
  unfold rowSum
  simp only [show ∀ j : ℕ, beta (r + 1) (j + 1) =
      (2 * (r : ℤ) + 1)^2 * beta r (j + 1) - beta r j from fun j => by rw [beta],
    sum_sub_distrib, ← mul_sum]
  rw [sum_range_succ (fun j => beta r (j + 1)), outside r (r + 1) (by omega),
    sum_range_succ' (beta r), show beta r 0 = ((2 * r).factorial : ℤ) by rw [beta]]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a160480_c2.main := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    rw [stepSum, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    simp only [Nat.factorial_succ, pow_succ]
    push_cast
    ring
