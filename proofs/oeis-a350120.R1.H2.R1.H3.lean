import OMAReductions.R_oeis_a350120_R1_H2_R1

-- Credit: @sashaMSU
theorem OMA.solution : OMA.R_oeis_a350120_R1_H2_R1.H3 := by
  intro d p x y hp h hn
  obtain ⟨z, hz⟩ := h.symm.dvd
  let t := (z % p).toNat
  have ht : (t : ℤ) = z % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have he : x ≡ y + d * t [MOD d * p] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    rw [ht]
    refine ⟨-(z / p), ?_⟩
    linear_combination -hz + (d : ℤ) * (Int.emod_add_mul_ediv z p)
  refine ⟨t, Nat.pos_of_ne_zero ?_, by have := Int.emod_lt_of_pos z (by omega : 0 < (p : ℤ)); omega, he⟩
  intro h0
  exact hn (by simpa [h0] using he)
