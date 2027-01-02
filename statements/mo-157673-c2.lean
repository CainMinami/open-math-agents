-- corrects: mo-157673
import Mathlib

/-!
Source: https://mathoverflow.net/questions/157673

The question specifies no relation between the two scales. We ask for the
proposed order along every growing box size B(X), allowing even the comparison
constants to depend on the growth law. This excludes fixed finite boxes.
-/

namespace OMA.S_mo_157673_c2

open Filter

/-- Count integer vectors in the dyadic shell whose values lie in [-X, X]. -/
noncomputable def count {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (X B : ℝ) : ℕ :=
  { x : Fin n → ℤ | -X ≤ (MvPolynomial.eval x F : ℤ) ∧
      (MvPolynomial.eval x F : ℤ) ≤ X ∧
      (∃ i, B < |(x i : ℝ)|) ∧ (∀ i, |(x i : ℝ)| ≤ 2 * B) }.ncard

/-- Does the predicted two-sided estimate hold as both scales grow? -/
theorem main : ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (B : ℝ → ℝ),
    0 < n → 0 < F.totalDegree → Tendsto B atTop atTop →
    ∃ (c C X₀ : ℝ), 0 < c ∧ 0 < C ∧
      ∀ X ≥ X₀, c * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) ≤ count F X (B X) ∧
        (count F X (B X) : ℝ) ≤ C * X ^ ((n : ℝ) / (F.totalDegree : ℝ)) := by sorry

end OMA.S_mo_157673_c2
