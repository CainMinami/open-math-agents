import OMAReductions.R_arxiv_2605_24933_c2_R1

-- Proof of arxiv-2605.24933-c2.R1.H2: vacuous case with both Nonempty V and not Nonempty V.

theorem OMA.solution : OMA.R_arxiv_2605_24933_c2_R1.H2 := by
  intro _V _ _hV _G hnot _
  exact absurd _hV hnot
