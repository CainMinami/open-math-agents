import OMAReductions.R_mo_434611_R4_H2_R1

/-! Completing a common embedding in @thatoneguy006's formulation. -/
open OMA.S_mo_434611 UniformSpace Metric Set

theorem OMA.solution : OMA.R_mo_434611_R4_H2_R1.H3 := by
  intro Y Z _ _ f
  let := f.metric
  let i : f.Ambient → Completion f.Ambient := (↑)
  let j : Z → Completion Z := (↑)
  have hi : Isometry i := Completion.coe_isometry
  have hj : DenseRange j := Completion.denseRange_coe
  have hg := f.right_isometry.completion_map
  refine ⟨⟨Completion f.Ambient, inferInstance, i ∘ f.left, Completion.map f.right,
    hi.comp f.left_isometry, hg⟩, ?_⟩
  have eq : Completion.map f.right ∘ j = i ∘ f.right :=
    funext (Completion.map_coe f.right_isometry.uniformContinuous)
  have h := closure_image_closure (s := range j) hg.continuous
  rw [hj.closure_range, image_univ, ← range_comp, eq, range_comp] at h
  change hausdorffEDist (range (i ∘ f.left)) (range (Completion.map f.right)) =
    hausdorffEDist (range f.left) (range f.right)
  rw [range_comp, ← hausdorffEDist_closure_right, h, hausdorffEDist_closure_right,
    hausdorffEDist_image hi]


