import OMAStatements.S_oeis_a119967_c2

open OMA.S_oeis_a119967_c2

private theorem increasingA : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  unfold a
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (show n / 2 + 1 ≤ (n + 1) / 2 + 1 by omega))
    (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro k _
  apply Nat.mul_le_mul_right
  generalize 2 * k = j
  cases j with
  | zero => simp
  | succ j => rw [Nat.choose_succ_succ]; exact Nat.le_add_left _ _

private theorem positiveResidual (n : ℕ) (hn : 4 ≤ n) : 0 < residual n := by
  have mono : Monotone (fun i => (a i : ℤ)) := fun _ _ h =>
    Int.ofNat_le.mpr (increasingA h)
  have h0 : (a 0 : ℤ) = 1 := by simp [a]
  have p : 0 < (a (n - 2) : ℤ) := by
    have := mono (Nat.zero_le (n - 2))
    dsimp at this
    omega
  have q : 0 ≤ (a (n - 1) : ℤ) := by positivity
  have z : (4 : ℤ) ≤ n := by omega
  have c : 0 ≤ ((n : ℤ) - 2) * (n - 3) := mul_nonneg (by omega) (by omega)
  unfold OMA.S_oeis_a119967_c2.residual
  dsimp only
  linarith only [
    mul_nonneg (mul_nonneg (show 0 ≤ (n : ℤ) + 2 by omega)
      (show 0 ≤ (n : ℤ) - 3 by omega))
      (sub_nonneg.mpr (mono (show n - 1 ≤ n by omega))),
    mul_nonneg (show 0 ≤ (n : ℤ) - 4 by omega) q,
    mul_nonneg c (sub_nonneg.mpr (mono (show n - 3 ≤ n - 2 by omega))),
    mul_nonneg c (sub_nonneg.mpr (mono (show n - 4 ≤ n - 2 by omega))),
    mul_pos (mul_pos (show 0 < (n : ℤ) - 2 by omega)
      (show 0 < (n : ℤ) + 1 by omega)) p]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a119967_c2.main) := by
  intro h
  exact (positiveResidual 100 (by decide)).ne' (h 100 (by decide))
