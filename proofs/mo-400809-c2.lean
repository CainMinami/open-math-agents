import OMAStatements.S_mo_400809_c2

open Set

theorem OMA.solution : type_of% @OMA.S_mo_400809_c2.main := by
  refine ⟨{(0, 0)}, ∅, convex_singleton (0, 0), isCompact_singleton, convex_empty, isCompact_empty, ?_⟩
  have hC : ({(0, 0)} : Set (ℝ × ℝ)) \ ∅ = {(0, 0)} := diff_empty
  rw [hC]
  refine ⟨singleton_nonempty _, ?_, ?_⟩
  · haveI : Unique ↥({(0, 0)} : Set (ℝ × ℝ)) := ⟨⟨⟨(0, 0), rfl⟩⟩, fun ⟨a, ha⟩ => by
      simp only [mem_singleton_iff] at ha
      ext <;> simp [ha]⟩
    infer_instance
  · rintro ⟨x, y, u, v, huv, h1, h2, _, _⟩
    have hfront : frontier ({(0, 0)} : Set (ℝ × ℝ)) ⊆ {(0, 0)} := by
      rw [frontier_eq_closure_inter_closure, isClosed_singleton.closure_eq]
      exact inter_subset_left
    have hxy : (x, y) = (0, 0) := mem_singleton_iff.mp (hfront h1.1)
    have hxyuv : (x + u, y + v) = (0, 0) := mem_singleton_iff.mp (hfront h2)
    apply huv
    rw [Prod.ext_iff] at hxy hxyuv ⊢
    exact ⟨by linarith [hxy.1, hxyuv.1], by linarith [hxy.2, hxyuv.2]⟩
