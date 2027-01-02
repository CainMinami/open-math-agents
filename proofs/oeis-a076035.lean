import OMAStatements.S_oeis_a076035

-- Credit: @Heart-galaxy

open PowerSeries OMA.S_oeis_a076035 in
-- The two generating functions differ by a constant after scaling.
theorem OMA.solution : type_of% @OMA.S_oeis_a076035.main := by
  intro n hn
  have u := PowerSeries.mul_inv_cancel denominator (by simp [denominator])
  have e : denominator⁻¹ = 4*((1-3*X*catalanGF)*denominator⁻¹)-3 := by
    unfold denominator at *
    grind
  rw [a,e,b]
  simp [← map_ofNat C,coeff_C,hn.ne']
