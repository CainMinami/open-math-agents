import OMAStatements.S_oeis_a267881_c2

namespace OMA.P_oeis_a267881_c2

open OMA.S_oeis_a267881_c2 PowerSeries

private lemma row1 (i : ℤ) : row 1 i = decide (i ≠ -1 ∧ i ≠ 0 ∧ i ≠ 1) := by
  rw [show row 1 i = rule (row 0 (i - 1)) (row 0 i) (row 0 (i + 1)) from rfl]
  simp only [row]
  rcases (by omega : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ (i < -2 ∨ 2 < i)) with
    rfl | rfl | rfl | rfl | rfl | h
  iterate 5 decide
  have h1 : i ≠ -2 := by omega
  have h2 : i ≠ -1 := by omega
  have h3 : i ≠ 0 := by omega
  have h4 : i ≠ 1 := by omega
  have h5 : i ≠ 2 := by omega
  have h6 : i - 1 ≠ 0 := by omega
  have h7 : i - 1 ≠ -1 := by omega
  have h8 : i - 1 ≠ 1 := by omega
  have h9 : i + 1 ≠ 0 := by omega
  have h10 : i + 1 ≠ -1 := by omega
  have h11 : i + 1 ≠ 1 := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ne_eq, not_false_eq_true,
    and_self, decide_true, decide_false]
  decide

private lemma row2 (i : ℤ) : row 2 i = decide (i ≠ -1 ∧ i ≠ 1) := by
  rw [show row 2 i = rule (row 1 (i - 1)) (row 1 i) (row 1 (i + 1)) from rfl]
  simp only [row1]
  rcases (by omega : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ (i < -2 ∨ 2 < i)) with
    rfl | rfl | rfl | rfl | rfl | h
  iterate 5 decide
  have h1 : i ≠ -2 := by omega
  have h2 : i ≠ -1 := by omega
  have h3 : i ≠ 0 := by omega
  have h4 : i ≠ 1 := by omega
  have h5 : i ≠ 2 := by omega
  have h6 : i - 1 ≠ 0 := by omega
  have h7 : i - 1 ≠ -1 := by omega
  have h8 : i - 1 ≠ 1 := by omega
  have h9 : i + 1 ≠ 0 := by omega
  have h10 : i + 1 ≠ -1 := by omega
  have h11 : i + 1 ≠ 1 := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ne_eq, not_false_eq_true,
    and_self, decide_true, decide_false]
  decide

private lemma row3 (i : ℤ) : row 3 i = decide (i ≠ 0) := by
  rw [show row 3 i = rule (row 2 (i - 1)) (row 2 i) (row 2 (i + 1)) from rfl]
  simp only [row2]
  rcases (by omega : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 ∨ (i < -2 ∨ 2 < i)) with
    rfl | rfl | rfl | rfl | rfl | h
  iterate 5 decide
  have h1 : i ≠ -2 := by omega
  have h2 : i ≠ -1 := by omega
  have h3 : i ≠ 0 := by omega
  have h4 : i ≠ 1 := by omega
  have h5 : i ≠ 2 := by omega
  have h6 : i - 1 ≠ 0 := by omega
  have h7 : i - 1 ≠ -1 := by omega
  have h8 : i - 1 ≠ 1 := by omega
  have h9 : i + 1 ≠ 0 := by omega
  have h10 : i + 1 ≠ -1 := by omega
  have h11 : i + 1 ≠ 1 := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ne_eq, not_false_eq_true,
    and_self, decide_true, decide_false]
  decide

/-- From row 4 on every cell is ON. -/
private lemma rowFull (k : ℕ) : ∀ i : ℤ, row (k + 4) i = true := by
  induction k with
  | zero =>
    intro i
    rw [show row (0 + 4) i = rule (row 3 (i - 1)) (row 3 i) (row 3 (i + 1)) from rfl]
    simp only [row3]
    rcases (by omega : i = -1 ∨ i = 0 ∨ i = 1 ∨ (i < -1 ∨ 1 < i)) with rfl | rfl | rfl | h
    iterate 3 decide
    have h3 : i ≠ 0 := by omega
    have h6 : i - 1 ≠ 0 := by omega
    have h9 : i + 1 ≠ 0 := by omega
    simp only [h3, h6, h9, ne_eq, not_false_eq_true, decide_true]
    decide
  | succ k ih =>
    intro i
    rw [show row (k + 1 + 4) i = rule (row (k + 4) (i - 1)) (row (k + 4) i)
      (row (k + 4) (i + 1)) by rw [show k + 1 + 4 = (k + 4) + 1 by omega]; rfl]
    rw [ih, ih, ih]
    decide

private lemma a0 : a 0 = 1 := by decide
private lemma a1 : a 1 = 0 := by decide
private lemma a2 : a 2 = 3 := by decide
private lemma a3 : a 3 = 6 := by decide

private lemma aFull (n : ℕ) (hn : 4 ≤ n) : a n = 2 * n + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a, rowFull]

end OMA.P_oeis_a267881_c2

open OMA.P_oeis_a267881_c2 OMA.S_oeis_a267881_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267881_c2.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [aFull n (by omega), aFull (n - 1) (by omega), aFull (n - 2) (by omega)]
    omega
  · have hf : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 2
        = PowerSeries.mk (fun n => (a n : ℤ)) - X ^ 1 * PowerSeries.mk (fun n => (a n : ℤ))
          - X ^ 1 * PowerSeries.mk (fun n => (a n : ℤ))
          + X ^ 2 * PowerSeries.mk (fun n => (a n : ℤ)) := by ring
    have hr : (1 - 2 * X + 4 * X ^ 2 - X ^ 5 : ℤ⟦X⟧) = 1 - (X + X) + (X ^ 2 + X ^ 2 + X ^ 2 + X ^ 2) - X ^ 5 := by ring
    rw [hf, hr]
    ext n
    simp only [map_add, map_sub, coeff_X_pow_mul', coeff_mk, coeff_X, coeff_one, coeff_X_pow]
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;>
        simp [a0, a1, a2, a3, aFull 4 (by omega), aFull 5 (by omega)]
    · have g0 : n ≠ 0 := by omega
      have g1 : n ≠ 1 := by omega
      have g2 : n ≠ 2 := by omega
      have g3 : n ≠ 5 := by omega
      have g4 : 1 ≤ n := by omega
      have g5 : 2 ≤ n := by omega
      rw [aFull n (by omega), aFull (n - 1) (by omega), aFull (n - 2) (by omega)]
      simp only [g0, g1, g2, g3, g4, g5, if_true, if_false]
      omega
