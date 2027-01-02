import OMAReductions.R_arxiv_2306_10387_c2_R1

-- Step arxiv-2306.10387-c2.R1.H2: vacuous empty-poset branch
-- Credit: @CosmicCrusader23

theorem OMA.solution : OMA.R_arxiv_2306_10387_c2_R1.H2 := by
  intro P _ _ hP hne
  exact absurd hP hne
