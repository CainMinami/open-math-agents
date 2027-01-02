import OMAReductions.R_oeis_a200324_c2_R1

open OMA.S_oeis_a200324_c2 Finset Filter

theorem OMA.solution : OMA.R_oeis_a200324_c2_R1.H1 := by
  intro m p hl hr hc
  by_contra h
  apply Nat.not_lt_of_ge hc
  apply lt_of_lt_of_le _ (card_le_card (s := Icc p (p+m)) ?_)
  · rw [Nat.card_Icc]
    omega
  intro t ht
  obtain ⟨hp,ht'⟩ := mem_Icc.mp ht
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro k hk hpk
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hk
  exact h ⟨k,by omega,by omega,hpk⟩

