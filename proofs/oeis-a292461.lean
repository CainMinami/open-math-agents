import OMAStatements.S_oeis_a292461


open PowerSeries OMA.S_oeis_a292461 in
-- Eliminate the square root before extracting coefficients.
theorem OMA.solution : type_of% @OMA.S_oeis_a292461.main := by
  intro S G s _ g n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  have h : 2*S^2*d⁄dX ℚ (S) = d⁄dX ℚ (S^2)*(S) := by simp; ring
  rw [s,show S=2*G-1+X+X^2 from by grind] at h
  simp [← map_ofNat C, Derivation.leibniz] at h
  simp only [map_ofNat] at h
  ring_nf at h
  apply_fun coeff (m+5) at h
  simp [← map_ofNat C,coeff_X_pow_mul',coeff_derivative] at h ⊢
  grind
