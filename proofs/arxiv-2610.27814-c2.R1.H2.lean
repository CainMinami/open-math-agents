import OMAReductions.R_arxiv_2610_27814_c2_R1

-- Credit: @chrisneeley

open OMA.S_arxiv_2610_27814_c2

theorem OMA.solution : OMA.R_arxiv_2610_27814_c2_R1.H2 := by
  intro T hne hT
  have hT0 : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  subst hT0
  obtain ⟨e⟩ := hT.2.2
  have hx := (e.symm ⟨0, by simp⟩).property
  simp at hx
