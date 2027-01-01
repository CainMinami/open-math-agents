import OMAStatements.S_mo_400809_c2

open Set

theorem OMA.solution : type_of% @OMA.S_mo_400809_c2.main := by
  let A : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ {0}
  let B : Set (ℝ × ℝ) := Icc (-1) 0 ×ˢ Icc (-1) 1
  have hA : IsCompact A := isCompact_Icc.prod isCompact_singleton
  refine ⟨A, B, (convex_Icc _ _).prod (convex_singleton _), hA,
    (convex_Icc _ _).prod (convex_Icc _ _), isCompact_Icc.prod isCompact_Icc, ?_⟩
  have he : A \ B = Ioc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    ext ⟨x,y⟩
    simp only [A, B, mem_sdiff, mem_prod, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨hl,hr⟩,rfl⟩,hn⟩
      exact ⟨⟨lt_of_not_ge (fun h => hn ⟨⟨hl,h⟩,by norm_num⟩),hr⟩,rfl⟩
    · rintro ⟨⟨hl,hr⟩,rfl⟩
      exact ⟨⟨⟨by linarith,hr⟩,rfl⟩,fun h => hl.not_ge h.1.2⟩
  have hn : (A \ B).Nonempty := by
    rw [he]
    exact ⟨(1,0), ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hc : Convex ℝ (A \ B) := by
    rw [he]
    exact (convex_Ioc _ _).prod (convex_singleton _)
  have : ContractibleSpace ↥(A \ B) := hc.contractibleSpace hn
  refine ⟨hn, inferInstance, ?_⟩
  have line : ∀ p ∈ frontier (A \ B), p.2 = 0 := by
    intro p hp
    have hpA : p ∈ A := closure_minimal sdiff_subset hA.isClosed (frontier_subset_closure hp)
    exact hpA.2
  rintro ⟨x,y,u,v,hne,h₀,h₁,_,h₃⟩
  have hy : y = 0 := line _ h₀.1
  have hv : y + v = 0 := line _ h₁
  have hu : y + u = 0 := line _ h₃
  exact hne (Prod.ext (show u = 0 by linarith) (show v = 0 by linarith))
