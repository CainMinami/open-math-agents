import OMAStatements.S_mo_347601_c2

open Matrix Finset OMA.S_mo_347601_c2

private lemma spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) (t : ℝ) :
    (A - Matrix.scalar _ t).det = ∏ i, (h.eigenvalues i - t) := by
  rw [← neg_sub, Matrix.det_neg, ← Matrix.eval_charpoly, h.charpoly_eq]
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Fintype.card_fin]
  conv_rhs => arg 2; ext i; rw [← neg_sub, ← neg_one_mul]
  rw [Finset.prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_347601_c2.main := by
  intro n hn α β x ha _hb hx
  let u := fun i => Real.sqrt (α i / (n * x))
  have h : (model α β x).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    by_cases e : i = j
    · subst j
      simp [model]
    · simp [model, vecMulVec, e, Ne.symm e, mul_comm]
  refine ⟨h, ?_⟩
  let f := fun t : ℝ => ∑ i, (β i - α i / x - t) * ∏ j ∈ univ.erase i, (β j - t)
  let g := fun t : ℝ => (n : ℝ) * ∏ i, (h.eigenvalues i - t)
  have hc := isClosed_eq (show Continuous f by unfold f; fun_prop)
    (show Continuous g by unfold g; fun_prop)
  have dens := (Set.finite_range β).countable.dense_compl ℝ
  suffices hs : (Set.range β)ᶜ ⊆ {t | f t = g t} from
    fun t => closure_minimal hs hc (dens t)
  intro t ht
  change f t = g t
  let d := fun i => β i - t
  have hd (i) : d i ≠ 0 := sub_ne_zero.mpr fun e => ht ⟨i, e⟩
  let w := fun i => -u i / d i
  have fac : model α β x - Matrix.scalar _ t =
      diagonal d * (1 + replicateCol Unit w * replicateRow Unit u) := by
    ext i j
    rw [Matrix.diagonal_mul]
    have hw : d i * w i = -u i := by
      unfold w
      exact mul_div_cancel₀ _ (hd i)
    rw [Matrix.add_apply, mul_add, Matrix.mul_apply, Fintype.sum_unique,
      replicateCol_apply, replicateRow_apply, ← mul_assoc, hw]
    by_cases e : i = j
    · subst j
      simp [model, vecMulVec, u, d, Matrix.scalar_apply]
      ring
    · simp [model, vecMulVec, u, Matrix.scalar_apply, e]
  unfold f g
  rw [← spectral h, fac, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct]
  let D := ∏ j, d j
  change _ = (n : ℝ) * (D * (1 + ∑ i, u i * w i))
  rw [mul_add D, mul_one, mul_add, Finset.mul_sum, Finset.mul_sum]
  have nc : (n : ℝ) * D = ∑ _i : Fin n, D := by simp
  rw [nc, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hu : u i ^ 2 = α i / (n * x) :=
    Real.sq_sqrt (div_nonneg (ha i).le (by positivity))
  have hD : D = d i * ∏ j ∈ univ.erase i, d j :=
    (Finset.mul_prod_erase _ d hi).symm
  rw [hD]
  rw [show β i - α i / x - t = d i - α i / x by unfold d; ring]
  change (d i - α i / x) * (∏ j ∈ univ.erase i, d j) = _
  unfold w
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hi' := hd i
  have H : (n : ℝ) * (u i ^ 2) = α i / x := by
    rw [hu]
    field_simp
  rw [← H]
  field_simp
  ring
