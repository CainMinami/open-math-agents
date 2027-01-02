import OMAStatements.S_mo_277912_c2

open Finset Matrix OMA.S_mo_277912_c2

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem rowBound (A : Matrix I I ℂ) (i : I) :
    ∑ j, ‖A.adjugate i j‖ ≤ ∏ k ∈ univ.erase i, ∑ t, ‖A t k‖ := by
  classical
  let w (σ : Equiv.Perm I) := ∏ k ∈ univ.erase i, ‖A (σ k) k‖
  have entry (j : I) : ‖A.adjugate i j‖ ≤
      ∑ σ : Equiv.Perm I, if σ i = j then w σ else 0 := by
    change ‖A.adjugateᵀ j i‖ ≤ _
    rw [adjugate_transpose, adjugate_apply, updateRow_transpose, det_transpose, det_apply']
    refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [norm_mul, norm_prod, ← mul_prod_erase _ _ (mem_univ i)]
    have e : (∏ k ∈ univ.erase i, ‖(A.updateCol i (Pi.single j 1)) (σ k) k‖) = w σ := by
      exact prod_congr rfl fun k hk => by rw [updateCol_apply, if_neg (mem_erase.mp hk).1]
    rw [e, updateCol_apply, if_pos rfl, Pi.single_apply]
    rcases Int.units_eq_one_or σ.sign with h | h <;> by_cases hj : σ i = j <;> simp [h, hj]
  refine (sum_le_sum (fun j _ => entry j)).trans ?_
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  let f (k t : I) : ℝ := if k = i then (if t = i then 1 else 0) else ‖A t k‖
  let g (σ : Equiv.Perm I) (k : I) := if k = i then i else σ k
  have inj : Function.Injective g := by
    intro σ τ h
    have e (k : I) (hk : k ≠ i) : σ k = τ k := by
      simpa [g, hk] using congrFun h k
    ext k
    by_cases hk : k = i
    · subst k
      obtain ⟨l, hl⟩ := τ.surjective (σ i)
      by_cases hi : l = i
      · exact hi ▸ hl.symm
      · exact (hi (σ.injective ((e l hi).trans hl))).elim
    exact e k hk
  have rhs : (∏ k, ∑ t, f k t) = ∏ k ∈ univ.erase i, ∑ t, ‖A t k‖ := by
    rw [← mul_prod_erase _ _ (mem_univ i), show (∑ t, f i t) = 1 by simp [f], one_mul]
    exact prod_congr rfl fun k hk => by simp [f, (mem_erase.mp hk).1]
  rw [← rhs, Fintype.prod_sum]
  refine le_trans (b := ∑ x ∈ univ.image g, ∏ k, f k (x k)) ?_ ?_
  · rw [sum_image inj.injOn]
    apply sum_le_sum
    intro σ _
    rw [← mul_prod_erase _ (fun k => f k (g σ k)) (mem_univ i),
      show f i (g σ i) = 1 by simp [f,g], one_mul]
    exact le_of_eq (prod_congr rfl fun k hk => by simp [g,f,(mem_erase.mp hk).1])
  · apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro x _ _
    exact prod_nonneg fun k _ => by unfold f; split_ifs <;> positivity

theorem OMA.solution : type_of% @OMA.S_mo_277912_c2.main := by
  intro n r A sparse hdet
  have mass (k : Idx n r) : (∑ t, ‖A t k‖) = columnMass A k := by
    unfold columnMass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    split
    next hb =>
      apply sum_eq_single_of_mem k.2.2 (mem_univ _)
      intro t _ ht
      rw [sparse (b,a,t) k hb ht, norm_zero]
    next => rfl
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro i _
  refine (sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)).trans ?_
  apply pow_le_pow_left₀ (sum_nonneg fun j _ => norm_nonneg _) _ 2
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    norm_mul, norm_inv, ← Finset.mul_sum]
  rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (norm_pos_iff.mpr hdet)).le
  simpa only [mass] using rowBound A i
