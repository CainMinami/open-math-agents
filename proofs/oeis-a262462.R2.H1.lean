import OMAReductions.R_oeis_a262462_R2

-- Step oeis-a262462.R2.H1: hypothesis H1 of reduction oeis-a262462.R2
-- Credit: @chrisneeley
-- H1 := ∀ C : ℝ, 0 ≤ C → ∀ᶠ X : ℕ in atTop,   let L := Nat.primeCounting ((2 * X) ^ 2)   C < (X : ℝ) / L * L.sqrt

theorem OMA.solution : OMA.R_oeis_a262462_R2.H1 :=
  OMA.R_oeis_a262462_R2.reference_growth

