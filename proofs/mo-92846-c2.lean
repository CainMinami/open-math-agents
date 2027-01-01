import OMAStatements.S_mo_92846_c2

open OMA.S_mo_92846_c2 Matrix

private theorem blocks_zero {n p : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hb : skewBlocks B) (hc : B * metric n p * B * metric n p * B = 0) :
    B = 0 := by
  ext i j
  change B i j = 0
  by_contra hij
  have hji : B j i ≠ 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hb.1
    change B j i = -B i j at h
    exact h.symm ▸ neg_ne_zero.mpr hij
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hc
  rw [Matrix.zero_apply, Matrix.mul_apply, Finset.sum_eq_single i] at h
  · rw [metric, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_eq_single j] at h
    · rw [Matrix.mul_diagonal] at h
      split_ifs at h <;> simp [hij, hji] at h
    · intro k _ hkj
      rw [Matrix.mul_diagonal, show B i k = 0 from
        Classical.byContradiction fun hk => hkj (hb.2 i k j hk hij)]
      simp
    · simp
  · intro k _ hki
    have hkj : B k j = 0 := by
      by_contra hk
      have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k) hb.1
      change B k j = -B j k at e
      exact hki (hb.2 j k i (by simpa [e] using hk) hji)
    rw [hkj, mul_zero]
  · simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92846_c2.main) := by
  intro hall
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    (if j.val = 2 then 1 else 0) - (if i.val = 2 then 1 else 0)
  have ha : A.transpose = -A := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply, neg_sub]
  let J := metric 3 1
  have hc : A * J * A * J * A = 0 := by
    ext i j
    unfold J metric
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Fin.ext_iff, Fin.val_succ, Fin.val_zero]
  obtain ⟨O, hd, ho, hb⟩ := hall 3 1 (by decide) (by decide) A ha
  have hz : O * A * O.transpose = 0 := by
    apply blocks_zero (p := 1) hb
    change O.transpose * J * O = J at ho
    calc
      _ = O * A * (O.transpose * J * O) * A * (O.transpose * J * O) * A * O.transpose := by
        simp only [J, Matrix.mul_assoc]
      _ = O * (A * J * A * J * A) * O.transpose := by
        rw [ho]
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hc, mul_zero, zero_mul]
  have hu : IsUnit O.det := hd.symm ▸ isUnit_one
  have ht : IsUnit O.transpose.det := by rwa [Matrix.det_transpose]
  have he := congrArg (fun M => O⁻¹ * M * O.transpose⁻¹) hz
  simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul O hu, one_mul, mul_zero, zero_mul] at he
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ht, mul_one] at he
  have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) he
  change (1 : ℝ) - 0 = 0 at this
  norm_num at this
