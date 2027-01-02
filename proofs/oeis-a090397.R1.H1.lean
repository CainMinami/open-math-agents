import OMAReductions.R_oeis_a090397_R1

open OMA.S_oeis_a090397

theorem OMA.solution : OMA.R_oeis_a090397_R1.H1 :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide⟩,
   fun h2 => (Filter.tendsto_add_atTop_iff_nat 6).mp h2⟩
