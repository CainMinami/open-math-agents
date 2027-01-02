import OMAStatements.S_oeis_a114278_c2
open PowerSeries Matrix Finset OMA.S_oeis_a114278_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a114278_c2.main := by
  intro n
  have ht : (corner n).IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [corner, column, coeff_X_pow_mul', not_le.mpr h]
  have hd : (corner n).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ ht]
    apply Finset.prod_eq_one
    intro i _
    simp [corner, column, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,
      Finset.sum_range_succ']
  refine ⟨hd, ?_⟩
  have hc (i : Fin (n+1)) : corner n i 0 = 1 := by
    simp [corner, column]
  have hi := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℚ =>
      M (Fin.last n) 0) ((corner n).nonsing_inv_mul (hd ▸ isUnit_one))
  simp only [Matrix.mul_apply, hc, mul_one, Matrix.one_apply] at hi
  rw [hi]
  cases n <;> simp [Fin.ext_iff]
