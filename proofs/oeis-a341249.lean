import OMAStatements.S_oeis_a341249

open OMA.S_oeis_a341249 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341249.main) := by
  intro h
  have h2 := (h 2 one_le_two).2
  have hs : ⌊s * (2 : ℝ)⌋ = (2 : ℤ) := by
    rw [Int.floor_eq_iff]
    simp [s]
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have ha := Int.floor_le (r * ⌊s * (2 : ℝ)⌋)
  simp only [a, hs, Nat.cast_ofNat, Int.cast_ofNat] at *
  simp only [r, s] at *
  nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
