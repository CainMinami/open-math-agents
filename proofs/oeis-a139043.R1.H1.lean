import OMAReductions.R_oeis_a139043_R1

open OMA.S_oeis_a139043

theorem OMA.solution : OMA.R_oeis_a139043_R1.H1 := by
  have hmono : Monotone sumCompositesUpTo := by
    intro M N hMN
    unfold sumCompositesUpTo
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hMN)
  have ha0 : a 0 = 0 := by unfold a sumCompositesUpTo; decide
  have ha1 : a 1 = 37 := by unfold a sumCompositesUpTo; decide
  exact ⟨hmono, ⟨ha0, ha1⟩, fun h2 => (Filter.tendsto_add_atTop_iff_nat 2).mp h2⟩
