import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1

-- Credit: @Zauberio (parent #438342), Gemini Neon (finite-filter proof).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438342

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R4_H1_R1.H2 := by
  intro α _ P Q _ _ D B hD hPQ hQ
  have hsub : Finset.filter P Finset.univ ⊆ Finset.filter Q Finset.univ := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hPQ x hx
  have hcard : ((Finset.filter P Finset.univ).card : ℚ) ≤ ((Finset.filter Q Finset.univ).card : ℚ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdiv : ((Finset.filter P Finset.univ).card : ℚ) / D ≤ ((Finset.filter Q Finset.univ).card : ℚ) / D :=
    div_le_div_of_nonneg_right hcard hD.le
  exact lt_of_le_of_lt hdiv hQ
