-- corrects: mo-311198
import Mathlib

/-!
MathOverflow 311198. We give a fixed-radius bound accounting for all sheets
in each ambient ball, and a small-radius bound in terms of total volume alone.
Mathlib uses diameter normalization for Hausdorff measure, hence the factor
(2ε)^k. The small-radius threshold may depend on the embedded manifold.
-/

open MeasureTheory Metric Manifold
open scoped ENNReal ContDiff

namespace OMA.S_mo_311198_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Minimum cardinality of a cover by ambient closed balls, infinity if none is finite. -/
noncomputable def coveringNumber {d : ℕ} (ε : ℝ) (M : Set (E d)) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (_ : ∃ p : Fin n → E d, M ⊆ ⋃ i, closedBall (p i) ε), (n : ℝ≥0∞)

theorem main : ∀ (d k : ℕ), k < d → ∀ (M : Set (E d))
    [ChartedSpace (E k) M] [IsManifold 𝓘(ℝ, E k) ∞ M],
    IsSmoothEmbedding 𝓘(ℝ, E k) 𝓘(ℝ, E d) ∞ (Subtype.val : M → E d) →
    (∀ ε : ℝ, 0 < ε →
      μH[(k : ℝ)] M / (⨆ x : E d, μH[(k : ℝ)] (M ∩ closedBall x ε)) ≤
        coveringNumber ε M) ∧
    (∀ A : ℝ≥0∞, A < μH[(k : ℝ)] M → ∃ δ : ℝ, 0 < δ ∧
      ∀ ε : ℝ, 0 < ε → ε < δ →
        A / ENNReal.ofReal (2 * ε) ^ k ≤ coveringNumber ε M) := by sorry

end OMA.S_mo_311198_c2
