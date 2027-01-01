import OMAStatements.S_mo_285544_c2

open Matrix

namespace OMA.S_mo_285544_c2

variable {n : ℕ} {A Y : Matrix (Fin n) (Fin n) ℝ}

private theorem unit_of_columns
    (h : ∀ i, i.val ≠ 0 → ∀ c, (A * Y) i c = (1 : Matrix (Fin n) (Fin n) ℝ) i c)
    (hz : ∀ c, c.val = 0 → ∃ j, Y j c ≠ 0) : IsUnit Y.det := by
  rw [isUnit_iff_ne_zero]
  intro hd
  obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have ho (i : Fin n) (hi : i.val ≠ 0) : v i = 0 := by
    have e : ((A * Y) *ᵥ v) i = 0 := by
      rw [← mulVec_mulVec, he, mulVec_zero, Pi.zero_apply]
    have r : (A * Y) i = (1 : Matrix (Fin n) (Fin n) ℝ) i := funext (h i hi)
    change (A * Y) i ⬝ᵥ v = 0 at e
    rw [r] at e
    exact (congrFun (one_mulVec v) i).symm.trans e
  apply hv
  funext c
  by_cases hc : c.val = 0
  · obtain ⟨j, hj⟩ := hz c hc
    have e := congrFun he j
    change ∑ i, Y j i * v i = 0 at e
    rw [Finset.sum_eq_single c] at e
    · exact (mul_eq_zero.mp e).resolve_left hj
    · intro i _ hi
      rw [ho i (fun hi0 => hi (Fin.ext (hi0.trans hc.symm))), mul_zero]
    · simp
  · exact ho c hc

private theorem column_sum (B : Matrix (Fin n) (Fin n) ℝ) (hb : IsUnit B.det)
    (j : Fin n) : ∑ i, B i j * B⁻¹ j i = 1 := by
  simp_rw [mul_comm (B _ j)]
  rw [← Matrix.mul_apply, B.nonsing_inv_mul hb, Matrix.one_apply_eq]

end OMA.S_mo_285544_c2

open OMA.S_mo_285544_c2

theorem OMA.solution : type_of% @OMA.S_mo_285544_c2.main := by
  intro n M hM N
  constructor
  · rintro ⟨hN, he⟩
    refine ⟨N, N⁻¹, ?_, fun c _ j => (he c j).symm, ?_, (N.nonsing_inv_nonsing_inv hN).symm⟩
    · intro i _ c
      rw [N.mul_nonsing_inv hN]
    · intro c _
      by_contra! h
      have d : (N * N⁻¹) c c = 1 := by rw [N.mul_nonsing_inv hN, Matrix.one_apply_eq]
      simp [Matrix.mul_apply, h] at d
  · rintro ⟨A, Y, h, hp, hz, rfl⟩
    have hy := unit_of_columns h hz
    have hn := Y.isUnit_nonsing_inv_det hy
    refine ⟨hn, ?_⟩
    have other (i : Fin n) (hi : i.val ≠ 0) (j : Fin n) :
        M i j * M⁻¹ j i = Y⁻¹ i j * Y⁻¹⁻¹ j i := by
      have row : (A * Y) i = (1 : Matrix (Fin n) (Fin n) ℝ) i := funext (h i hi)
      have a : A i j = Y⁻¹ i j := by
        calc
          A i j = (A * Y * Y⁻¹) i j := by rw [Y.mul_nonsing_inv_cancel_right A hy]
          _ = ((1 : Matrix (Fin n) (Fin n) ℝ) * Y⁻¹) i j := by
            exact congrArg (fun r : Fin n → ℝ => ∑ k, r k * Y⁻¹ k j) row
          _ = Y⁻¹ i j := by rw [one_mul]
      rw [Y.nonsing_inv_nonsing_inv hy, ← a, hp i hi j]
    intro i j
    by_cases hi : i.val = 0
    · have e := (column_sum M hM j).trans (column_sum Y⁻¹ hn j).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => Y⁻¹ k j * Y⁻¹⁻¹ j k) (Finset.mem_univ i)] at e
      refine add_right_cancel (e.trans (congrArg (Y⁻¹ i j * Y⁻¹⁻¹ j i + ·) ?_))
      apply Finset.sum_congr rfl
      intro k hk
      exact (other k (fun hk0 => (Finset.mem_erase.mp hk).1 (Fin.ext (hk0.trans hi.symm))) j).symm
    · exact other i hi j
