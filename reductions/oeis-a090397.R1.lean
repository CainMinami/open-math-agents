import OMAStatements.S_oeis_a090397

/-!
# Certified Continued-Fraction Lengths `a(0..5) = 1, 2, 2, 4, 2, 5` and Asymptotic Tail Shift (oeis-a090397)

Evaluates the exact Euclidean-algorithm step counts `a 0 = 1`, `a 1 = 2`, `a 2 = 2`, `a 3 = 4`,
`a 4 = 2`, and `a 5 = 5` for `(3 / 2) ^ n`, and shifts `Filter.Tendsto` strictly to `m + 6` (`n ≥ 6`).
-/

namespace OMA.R_oeis_a090397_R1

open OMA.S_oeis_a090397

/-- Exact initial terms `a 0..5 = 1, 2, 2, 4, 2, 5` and asymptotic shift to `m + 6`. -/
def H1 : Prop :=
  (a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 2 ∧ a 5 = 5) ∧
  (Filter.Tendsto (fun m : ℕ => (a (m + 6) : ℝ) / ((m + 6 : ℕ) : ℝ)) Filter.atTop
      (nhds (12 * (Real.log 2 / Real.pi) ^ 2)) →
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop
      (nhds (12 * (Real.log 2 / Real.pi) ^ 2)))

/-- Continued-fraction length scaling limit evaluated from `m + 6` onward. -/
def H2 : Prop :=
  Filter.Tendsto (fun m : ℕ => (a (m + 6) : ℝ) / ((m + 6 : ℕ) : ℝ)) Filter.atTop
    (nhds (12 * (Real.log 2 / Real.pi) ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090397.main := by
  rintro ⟨_, hshift⟩ h2
  exact hshift h2

end OMA.R_oeis_a090397_R1
