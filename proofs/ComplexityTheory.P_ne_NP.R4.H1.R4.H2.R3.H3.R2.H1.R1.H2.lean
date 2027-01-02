import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R1
-- Credit: @Zac0dev

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R3_H3_R2_H1_R1.H2 := by
  intro α _ P Q _ _ D B hD hPQ hQ
  have hcard : (@Finset.filter α P _ Finset.univ).card ≤ (@Finset.filter α Q _ Finset.univ).card :=
    Finset.card_le_card fun ⦃x⦄ hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hPQ x (Finset.mem_filter.mp hx).2⟩
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hD.le) hQ
