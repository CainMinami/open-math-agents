import OMAReductions.R_mo_434611_R4_H2_R1

/-! Extracting a separated sequence in @thatoneguy006's formulation. -/
open OMA.S_mo_434611 UniformSpace Metric Set

theorem OMA.solution : OMA.R_mo_434611_R4_H2_R1.H1 := by
  intro Y _ _
  by_cases h : TotallyBounded (univ : Set Y)
  · exact Or.inl ⟨h.isCompact_of_isClosed isClosed_univ⟩
  right
  rw [Metric.totallyBounded_iff] at h
  push Not at h
  obtain ⟨δ,hδ,fail⟩ := h
  have avoid : ∀ t : Set Y, t.Finite → ∃ x : Y, ∀ y ∈ t, δ ≤ dist x y := by
    intro t ht
    obtain ⟨x,_,hx⟩ := Set.not_subset.mp (fail t ht)
    refine ⟨x, fun y hy => le_of_not_gt fun hxy => hx ?_⟩
    exact mem_iUnion₂.mpr ⟨y,hy,Metric.mem_ball.mpr hxy⟩
  obtain ⟨u,hu⟩ := seq_of_forall_finite_exists avoid
  refine ⟨δ,u,hδ,fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · rw [dist_comm]
    exact hu j _ (mem_image_of_mem u h)
  · exact hu i _ (mem_image_of_mem u h)


