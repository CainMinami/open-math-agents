import OMAStatements.S_mo_175866_c2

namespace OMA.S_mo_175866_c2

variable {n : ℕ}

private theorem normSq (x : Fin n → ℝ) :
    Real.sqrt (x ⬝ᵥ x) ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

private theorem pivot (x y : Fin n → ℝ) :
    (x ⬝ᵥ direction x) * (y ⬝ᵥ direction x) = x ⬝ᵥ y := by
  by_cases h : x ⬝ᵥ x = 0
  · rw [dotProduct_self_eq_zero.mp h]
    simp
  have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 := fun e => h (by rw [← normSq x, e]; norm_num)
  simp only [direction, dotProduct_smul, smul_eq_mul, dotProduct_comm y x]
  field_simp
  rw [normSq]

private theorem splitRow (x y z : Fin n → ℝ) :
    (y ⬝ᵥ direction x) * (z ⬝ᵥ direction x) +
      (project (direction x) y ⬝ᵥ project (direction x) z) = y ⬝ᵥ z := by
  by_cases h : x ⬝ᵥ x = 0
  · rw [dotProduct_self_eq_zero.mp h]
    simp [direction, project]
  have hu : direction x ⬝ᵥ direction x = 1 := by
    have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 := fun e => h (by rw [← normSq x, e]; norm_num)
    simp only [direction, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
    exact (normSq x).symm
  simp only [project, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hu, dotProduct_comm (direction x) z]
  ring

private theorem correct (d : ℕ) (X : Rows d n) :
    (∀ i j, i < j → columns d X j i = 0) ∧
    (∀ i, 0 ≤ columns d X i i) ∧
    (∀ i j, (∑ k, columns d X k i * columns d X k j) = X i ⬝ᵥ X j) := by
  induction d with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨ht, hd, hg⟩ := ih (step X).2
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact False.elim ((Fin.not_lt_zero i) hij)
      | succ j =>
        cases i using Fin.cases with
        | zero => simp [columns]
        | succ i =>
          simpa only [columns, Fin.cons_succ] using ht i j (Fin.succ_lt_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [columns, Fin.cons_zero, step, direction, dotProduct_smul, smul_eq_mul]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      | succ i => simpa only [columns, Fin.cons_succ] using hd i
    · intro i j
      rw [Fin.sum_univ_succ]
      cases i using Fin.cases <;> cases j using Fin.cases
      · simp [columns, step, pivot]
      · simp [columns, step, pivot]
      · simp only [columns, Fin.cons_zero, Fin.cons_succ, step, mul_zero,
          Finset.sum_const_zero, add_zero]
        rw [mul_comm, pivot, dotProduct_comm]
      · simp only [columns, Fin.cons_zero, Fin.cons_succ, hg]
        exact splitRow _ _ _

end OMA.S_mo_175866_c2

open OMA.S_mo_175866_c2

theorem OMA.solution : type_of% @OMA.S_mo_175866_c2.main := by
  intro d n hn P
  obtain ⟨ht, hd, hg⟩ := correct d (centered P)
  refine ⟨fun i j hij => by simp [factor, ht i j hij],
    fun i => div_nonneg (hd i) (Real.sqrt_nonneg _), ?_⟩
  intro i j
  have h : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  simp only [factor, div_mul_div_comm, ← Finset.sum_div, hg, ← pow_two, Real.sq_sqrt h]
  rfl
