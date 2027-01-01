-- corrects: mo-227735
import Mathlib

/-!
For every continuous initial datum on the plane, the maximum over the
translated segment joining (t,0) to (0,t) gives a continuous viscosity
solution. Only positive times are tested. The formula extends to negative
times for convenience. The three components of D below are the partial
derivatives of the touching test function in x, y and t.
Source: https://mathoverflow.net/questions/227735
-/

namespace OMA.S_mo_227735_c2

noncomputable def value (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  sSup ((fun p : ℝ => g (z.1 + z.2.2 * p, z.2.1 + z.2.2 * (1 - p))) ''
    Set.Icc (0 : ℝ) 1)

theorem main : ∀ g : ℝ × ℝ → ℝ, Continuous g →
    Continuous (value g) ∧
    (∀ x y : ℝ, value g (x, y, 0) = g (x, y)) ∧
    ∀ (z : ℝ × ℝ × ℝ), 0 < z.2.2 →
    ∀ (φ : ℝ × ℝ × ℝ → ℝ) (D : (ℝ × ℝ × ℝ) →L[ℝ] ℝ), HasFDerivAt φ D z →
      (IsLocalMax (value g - φ) z → D (0, 0, 1) ≤ max (D (1, 0, 0)) (D (0, 1, 0))) ∧
      (IsLocalMin (value g - φ) z → max (D (1, 0, 0)) (D (0, 1, 0)) ≤ D (0, 0, 1)) := by sorry

end OMA.S_mo_227735_c2
