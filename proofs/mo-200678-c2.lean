import OMAStatements.S_mo_200678_c2

open OMA.S_mo_200678_c2

private theorem splitSum {α : Type} [Fintype α] {n : ℕ}
    (f : (Fin (n+1) → α) → ℕ) :
    ∑ x, f x = ∑ a : α, ∑ y : Fin n → α, f (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

private theorem countRows (k : ℕ) (w : Fin k → ℤ) (t : ℤ) :
    (∑ x : Fin k → Bool, if (∑ i, w i * bit (x i)) = t then 1 else 0) =
      ways k w t := by
  induction k generalizing t with
  | zero => simp [ways, eq_comm]
  | succ k ih =>
    rw [splitSum, Fintype.sum_bool, ways, add_comm, ← ih, ← ih]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, bit,
      Bool.false_eq_true, if_false, if_true, mul_zero, zero_add, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [add_comm]
    simp only [eq_sub_iff_add_eq]

private theorem expandRow {n : ℕ} (B : Fin n → Fin (n+1) → Bool)
    (x : Fin (n+1) → Bool) :
    ((Matrix.of (Fin.cons x B)).map bit).det =
      ∑ j, weights B j * bit (x j) := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have h : ((Matrix.of (Fin.cons x B)).map bit).submatrix Fin.succ j.succAbove =
      Matrix.of (fun i k : Fin n => bit (B i (j.succAbove k))) := by
    ext i k
    simp
  rw [h, weights, mul_right_comm]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_200678_c2.main := by
  intro n
  rw [Finset.card_filter, ← Matrix.of.sum_comp, splitSum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  simp only [expandRow]
  exact countRows _ _ _
