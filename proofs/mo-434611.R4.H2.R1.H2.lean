import OMAReductions.R_mo_434611_R4_H2_R1

/-! Restricting a common embedding in @thatoneguy006's formulation. -/
open OMA.S_mo_434611 UniformSpace Metric Set

theorem OMA.solution : OMA.R_mo_434611_R4_H2_R1.H2 := by
  intro Y Z _ _ e
  let := e.metric
  let j : Z → Completion Z := (↑)
  have hj : DenseRange j := Completion.denseRange_coe
  refine ⟨⟨e.Ambient, e.metric, e.left, e.right ∘ j, e.left_isometry,
    e.right_isometry.comp Completion.coe_isometry⟩, ?_⟩
  have h := closure_image_closure (s := range j) e.right_isometry.continuous
  rw [hj.closure_range, image_univ] at h
  change hausdorffEDist (range e.left) (range (e.right ∘ j)) =
    hausdorffEDist (range e.left) (range e.right)
  rw [range_comp, ← hausdorffEDist_closure_right, ← h, hausdorffEDist_closure_right]


