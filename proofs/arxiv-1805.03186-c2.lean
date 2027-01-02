import OMAStatements.S_arxiv_1805_03186_c2

open OMA.S_arxiv_1805_03186_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_03186_c2.main) := by
  intro h
  have hidden : Hidden 1 4 2 := by
    refine ⟨by decide, by decide, ?_⟩
    intro c
    have hc : c = (0, 0) := Subsingleton.elim _ _
    rw [hc]
    decide
  obtain ⟨q, _, hx, hy⟩ := h 1 (by decide) 4 2 hidden
  have hs : Solves (fun i => ∏ j, q (i, j)) (2 - 1) := by
    have ht : Solves (fun j => ∏ i, q (i, j)) (2 - 1) := hy.1
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa [Fin.prod_univ_one] using ht 0
  have hle : 4 - 1 ≤ 2 - 1 := hx.2 hs
  omega
