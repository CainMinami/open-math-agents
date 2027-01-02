import OMAStatements.S_mo_286594

-- Problem: mo-286594
-- Statement: statements/mo-286594.lean (declaration OMA.S_mo_286594.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_286594.main := by
  intro n s h
  by_contra hne
  push_neg at hne
  have hdisj : Disjoint s (s.image compl) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨i, hi⟩ := hne _ ha b hb'
    simp [Finset.mem_compl] at hi
  have h1 : (s ∪ s.image compl).card ≤ 2 ^ n := by
    simpa [Fintype.card_finset] using Finset.card_le_univ (s ∪ s.image compl)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ compl_injective] at h1
  omega
