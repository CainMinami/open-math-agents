import OMAReductions.R_oeis_a255746_R1

theorem OMA.solution : OMA.R_oeis_a255746_R1.H2 := by
  unfold OMA.R_oeis_a255746_R1.H2
  intro l hl
  by_cases h : l ∣ 35
  · refine ⟨1, le_refl _, fun h2 => ?_⟩
    have := Nat.dvd_gcd h h2
    norm_num at this
    exact hl.one_lt.ne' this
  · exact ⟨0, Nat.zero_le _, by simpa using h⟩
