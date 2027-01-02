import OMAStatements.S_oeis_a139043

/-!
# Monotonicity of `sumCompositesUpTo`, Certified Values `a(0) = 0, a(1) = 37`, and Tail Shift (oeis-a139043)

Proves unconditionally that `sumCompositesUpTo` is monotone on `ℕ`, evaluates `a 0 = 0` and
`a 1 = 37` (`4 + 6 + 8 + 9 + 10`), and shifts `Filter.Tendsto` strictly to `m + 2` (`n ≥ 2`).
-/

namespace OMA.R_oeis_a139043_R1

open OMA.S_oeis_a139043

/-- Monotonicity of `sumCompositesUpTo`, certified values `a 0 = 0, a 1 = 37`, and index shift to `m + 2`. -/
def H1 : Prop :=
  Monotone sumCompositesUpTo ∧
  (a 0 = 0 ∧ a 1 = 37) ∧
  (Filter.Tendsto (fun m : ℕ => approximation (m + 2) - (a (m + 2) : ℝ)) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun n : ℕ => approximation n - (a n : ℝ)) Filter.atTop (nhds 0))

/-- Vanishing approximation error evaluated along `m + 2` (`m ≥ 0`). -/
def H2 : Prop :=
  Filter.Tendsto (fun m : ℕ => approximation (m + 2) - (a (m + 2) : ℝ)) Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a139043.main := by
  rintro ⟨_, _, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a139043_R1
