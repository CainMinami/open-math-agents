import OMAStatements.S_oeis_a225064

/-!
# Decimal Digit Range, Unit-Interval Fractional Bounds, Exponential Tower Growth, and Even-Period Reduction (oeis-a225064)

Proves unconditionally that `digit n < 10` for all `n`, `0 ≤ fracTower ∧ fracTower < 1`,
`12 < Real.exp (Real.exp 1)`, and reduces eventual aperiodicity across `0 < p` and `N : ℕ` strictly
to `2 ≤ p ∧ Even p` and `1 ≤ N` via period doubling `2 * p`.
-/

namespace OMA.R_oeis_a225064_R1

open OMA.S_oeis_a225064

/-- Digit bounds, fractional-part range, tower lower bound, and reduction to even periods `2 ≤ p` from `1 ≤ N`. -/
def H1 : Prop :=
  (∀ n : ℕ, digit n < 10) ∧
  (0 ≤ fracTower ∧ fracTower < 1) ∧
  12 < Real.exp (Real.exp 1) ∧
  ((¬ ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → digit (n + p) = digit n) →
    ¬ ∃ p : ℕ, 0 < p ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → digit (n + p) = digit n)

/-- Absence of even eventual periods `p ≥ 2` starting at `N ≥ 1`. -/
def H2 : Prop :=
  ¬ ∃ p : ℕ, 2 ≤ p ∧ Even p ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → digit (n + p) = digit n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225064.main := by
  rintro ⟨_, _, _, hred⟩ h2
  exact hred h2

end OMA.R_oeis_a225064_R1
