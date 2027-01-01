import OMAStatements.S_mo_426045_c2

open Metric Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_426045_c2.main := by
  intro X _ _ K Y hK _ _ hKY D r hr flat peaks pits f _ _ herr _ x hx
  change f x ≤ r / 2 at hx
  obtain ⟨δ, hδ, he⟩ := herr
  have small : D x < r := by linarith [(abs_le.mp (he x)).1]
  have hc : Continuous D := continuous_infDist_pt K
  obtain ⟨a, ha, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn
    (hK.mono hKY).closure hc.continuousOn
  have upper : r ≤ D a := by
    apply csSup_le ((hK.mono hKY).image D)
    rintro _ ⟨y, hy, rfl⟩
    exact hmax (subset_closure hy)
  have fa : a ∈ frontier Y := by
    refine ⟨ha, fun hi => peaks a hi (hr.trans_le upper) ?_⟩
    exact hmax.isLocalMax (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi) subset_closure)
  by_contra hxy
  have xc : x ∈ closure (Yᶜ) := subset_closure hxy
  obtain ⟨b, hb, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
    (show (closure (Yᶜ)).Nonempty from ⟨x, xc⟩) hc.continuousOn
  have fb : b ∈ frontier Y := by
    rw [← frontier_compl]
    refine ⟨hb, fun hi => pits b ?_ ?_⟩
    · simpa only [interior_compl, mem_compl_iff] using hi
    · exact hmin.isLocalMin (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi) subset_closure)
  exact small.not_ge (upper.trans ((flat a fa b fb).le.trans (hmin xc)))
