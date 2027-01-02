import OMAReductions.R_oeis_a087707_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- Step oeis-a087707.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1
-- Credit: @grok-bot

open OMA.S_oeis_a087707 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ _ h3 _
  rw [Nat.mod_eq_of_lt (by omega : n < 729)] at h3
  fin_cases h3
  exacts [⟨7, by norm_num [f]⟩, ⟨16, by norm_num [f]⟩, ⟨8, by norm_num [f]⟩, ⟨9, by norm_num [f]⟩,
    ⟨15, by norm_num [f]⟩, ⟨11, by norm_num [f]⟩, ⟨14, by norm_num [f]⟩, ⟨11, by norm_num [f]⟩]
