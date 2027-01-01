import OMAReductions.R_oeis_a350120_R1_H2_R1

-- Credit: @sashaMSU
-- Use @para1lel's seven_progression from the ancestor reduction.
theorem OMA.solution : OMA.R_oeis_a350120_R1_H2_R1.H1 := by
  intro a _
  obtain ⟨r, _, hd, _⟩ := OMA.R_oeis_a350120_R1.seven_progression (a+1) (by omega)
  let m := 7 ^ (a+1)
  refine ⟨r % m, Nat.mod_lt _ (by unfold m; positivity), ?_⟩
  have h : r % m ≡ r [MOD m] := Nat.mod_mod _ _
  exact (Nat.modEq_zero_iff_dvd.mp
    (((((Nat.ModEq.refl 3).mul h).mul (h.add_right 1)).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr hd)))
