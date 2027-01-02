import OMAStatements.S_mo_159093_c2

open Filter Topology OMA.S_mo_159093_c2

theorem OMA.solution : type_of% @OMA.S_mo_159093_c2.main := by
  intro K u f _ _
  constructor
  · intro h s hs
    by_contra hout
    obtain ⟨L, a, ha, hb⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _).closure isClosed_closure hout
    obtain ⟨n, hn⟩ := (((h L).comp hs.tendsto_atTop).eventually
      (gt_mem_nhds ha)).exists
    exact (hb (u (s n)) (subset_closure (subset_convexHull ℝ _
      (Set.mem_range_self n)))).not_ge (le_of_lt hn)
  · intro h L
    apply tendsto_order.2
    constructor
    · intro a ha
      by_contra bad
      have hf : ∃ᶠ n in atTop, L (u n) ≤ a := by simpa [frequently_atTop] using bad
      obtain ⟨s, hs, hb⟩ := extraction_of_frequently_atTop hf
      apply ha.not_ge
      exact closure_minimal (convexHull_min (by rintro _ ⟨n, rfl⟩; exact hb n)
        (convex_halfSpace_le L.isLinear a)) (isClosed_le L.continuous continuous_const) (h s hs)
    · intro a ha
      by_contra bad
      have hf : ∃ᶠ n in atTop, a ≤ L (u n) := by simpa [frequently_atTop] using bad
      obtain ⟨s, hs, hb⟩ := extraction_of_frequently_atTop hf
      apply ha.not_ge
      exact closure_minimal (convexHull_min (by rintro _ ⟨n, rfl⟩; exact hb n)
        (convex_halfSpace_ge L.isLinear a)) (isClosed_le continuous_const L.continuous) (h s hs)
