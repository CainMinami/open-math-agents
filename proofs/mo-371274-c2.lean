import OMAStatements.S_mo_371274_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_371274_c2
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_371274_c2.main := by
  intro m n _ _ Ω _ P _ X W a v _ _ _ _ _ hW t ht
  let Y (k : Fin m × Fin n) (ω : Ω) := W ω k.1 k.2 - a
  let bad (k : Fin m × Fin n) :=
    {ω | t ≤ Y k ω} ∪ {ω | t ≤ -Y k ω}
  have tail (k : Fin m × Fin n) :
      P.real (bad k) ≤ 2 * Real.exp (-(t^2) / (2 * (v : ℝ))) := by
    have h : HasLaw (Y k) (gaussianReal 0 v) P := by
      simpa [Y] using gaussianReal_sub_const (hW k.1 k.2) a
    have g : HasSubgaussianMGF (Y k) v P := by
      constructor
      · intro s
        rw [← mgf_pos_iff, mgf_gaussianReal h.map_eq]
        exact Real.exp_pos _
      · intro s
        simp [mgf_gaussianReal h.map_eq]
    rw [two_mul]
    exact (measureReal_union_le _ _).trans
      (add_le_add (g.measure_ge_le ht) (g.neg.measure_ge_le ht))
  refine le_trans (b := P.real (⋃ k, bad k)) (measureReal_mono ?_) ?_
  · rintro ω ⟨j, hj⟩
    by_contra hout
    have bound (i : Fin m) : |W ω i j| ≤ |a| + t := by
      have hi : ω ∉ bad (i,j) := fun h => hout (Set.mem_iUnion.mpr ⟨(i,j), h⟩)
      change ¬ (t ≤ W ω i j - a ∨ t ≤ -(W ω i j - a)) at hi
      push Not at hi
      exact abs_le.mpr ⟨by linarith [neg_le_abs a], by linarith [le_abs_self a]⟩
    let S := space (X ω + W ω)
    let x := col (X ω) j
    have hy : col (X ω + W ω) j ∈ S := Submodule.subset_span (Set.mem_range_self j)
    have hd : ‖x - S.starProjection x‖ ≤ ‖col (W ω) j‖ := by
      rw [Submodule.starProjection_minimal]
      have he : x - col (X ω + W ω) j = -col (W ω) j := by
        ext i
        change X ω i j - (X ω i j + W ω i j) = -W ω i j
        ring
      refine (ciInf_le (show BddBelow (Set.range (fun z : S => ‖x - (z : EuclideanSpace ℝ (Fin m))‖)) from
        ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩) (⟨_, hy⟩ : S)).trans ?_
      change ‖x - col (X ω + W ω) j‖ ≤ _
      rw [he, norm_neg]
    apply (not_lt_of_ge ((pow_le_pow_left₀ (norm_nonneg _) hd 2).trans ?_)) hj
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin m, (|a| + t)^2 := by
        apply Finset.sum_le_sum
        intro i _
        change W ω i j ^ 2 ≤ _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
      _ = _ := by simp
  · refine (measureReal_iUnion_fintype_le bad).trans
      ((Finset.sum_le_sum (fun k _ => tail k)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    exact le_of_eq (by ring)
