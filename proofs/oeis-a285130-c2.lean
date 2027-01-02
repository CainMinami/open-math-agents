import OMAStatements.S_oeis_a285130_c2

open OMA.S_oeis_a285130_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285130_c2.main) := by
  rintro ⟨r, hr_lo, _, h⟩
  have h1 := h 1 2 (by decide)
  have hrank : rankAt (oddWord 1) 2 = 2 := by decide
  rw [hrank] at h1
  norm_num at h1
  linarith
