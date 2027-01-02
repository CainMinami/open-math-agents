import OMAStatements.S_mo_459869_c2

open Set MeasureTheory ProbabilityTheory Metric

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_459869_c2.main := by
  intro n m v i₀ A p e B C P μ q
  let : Nonempty A := ⟨p⟩
  have hCP : C = P := by
    unfold P
    rw [convexHull_range_eq_exists_affineCombination]
    rfl
  have hP : MeasurableSet P :=
    ((finite_range v).isCompact_convexHull ℝ).isClosed.measurableSet.preimage
      (continuous_subtype_val.comp e.continuous).measurable
  have hsub : P ⊆ B := by
    let r := ∑ i, dist (v i) (v i₀)
    have hb : convexHull ℝ (range v) ⊆ closedBall (v i₀) r := by
      apply convexHull_min _ (convex_closedBall _ _)
      rintro _ ⟨i, rfl⟩
      exact mem_closedBall.mpr (Finset.single_le_sum
        (f := fun j => dist (v j) (v i₀)) (fun j _ => dist_nonneg) (Finset.mem_univ i))
    intro x hx
    apply mem_closedBall.mpr
    rw [← e.isometry.dist_eq x 0]
    have hz : e 0 = p := by simp [e]
    rw [hz]
    exact mem_closedBall.mp (hb hx)
  have hi : (interior P).Nonempty := by
    have hn : (convexHull ℝ (range v)).Nonempty :=
      ⟨v i₀, subset_convexHull ℝ _ (mem_range_self i₀)⟩
    have hh := hn.intrinsicInterior (convex_convexHull ℝ _)
    rw [intrinsicInterior, image_nonempty, affineSpan_convexHull] at hh
    change (interior (e.toHomeomorph ⁻¹' (Subtype.val ⁻¹' convexHull ℝ (range v)))).Nonempty
    rwa [← e.toHomeomorph.image_symm, ← e.toHomeomorph.symm.image_interior, image_nonempty]
  have hp : 0 < μ P := lt_of_lt_of_le (isOpen_interior.measure_pos μ hi)
    (measure_mono interior_subset)
  have hb : μ B ≠ 0 := (hp.trans_le (measure_mono hsub)).ne'
  have hf : μ B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hm : MeasurableSet B := measurableSet_closedBall
  have he : B ∩ P = P := inter_eq_self_of_subset_right hsub
  rw [hCP]
  have hq : 0 < q P := by
    rw [show q = cond μ B from rfl, cond_apply hm, he]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr hf, hp⟩
  have eq : cond q P = cond μ P := by
    rw [show q = cond μ B from rfl, cond_cond_eq_cond_inter' hm hP hf, he]
  exact ⟨cond_isProbabilityMeasure_of_finite hb hf, hP, hq,
    by rw [eq]; exact cond_isProbabilityMeasure_of_finite hp.ne' (ne_top_of_le_ne_top hf (measure_mono hsub)), eq⟩
