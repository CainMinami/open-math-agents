-- corrects: mo-333367
import Mathlib

namespace OMA.S_mo_333367_c2

/-! We use normalized arc length via z = exp(2πit), 0 < t ≤ 1.
The inequality is written to the fourth power. Length q ≥ 2 ensures positive degree. -/

noncomputable def normalized (q : ℕ) (ε : Fin q → ℝ) (t : ℝ) : ℂ :=
  (∑ k : Fin q, (ε k : ℂ) * Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ (k : ℕ)) /
    (Real.sqrt q : ℂ)

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∀ ε : Fin q → ℝ,
      (∀ k, ε k = -1 ∨ ε k = 1) →
      (1 + c) ^ 4 < ∫ t in Set.Ioc (0 : ℝ) 1, ‖normalized q ε t‖ ^ 4 := by
  sorry

end OMA.S_mo_333367_c2
