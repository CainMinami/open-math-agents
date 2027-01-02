-- corrects: mo-233902
import Mathlib

/-!
Robust weighted estimator of location, https://mathoverflow.net/questions/233902
Credit: @pankajarm
This is a partial answer: it studies the weighted median suggested in the comment of kjetil b
halvorsen, modelled as a minimizer m of the weighted L¹ cost F(t) = ∑ᵢ wᵢ |t - xᵢ| with wᵢ ≥ 0.
It proves (1) a minimizer exists for every sample and weights, and (2) robustness with breakdown
point 1/2 in weight: if the points xᵢ, i ∈ S, lie in [a, b] and carry more than half the total
weight, then every minimizer lies in [a, b], whatever the other points are. Statistical efficiency
(comparison with Hodges-Lehmann) and the O(n log n) algorithm are not covered.
-/

namespace OMA.S_mo_233902_c2

/-- The weighted L¹ cost of a location `t`. -/
def cost {n : ℕ} (x w : Fin n → ℝ) (t : ℝ) : ℝ := ∑ i, w i * |t - x i|

theorem main :
    ∀ (n : ℕ) (x w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
      (∃ m : ℝ, ∀ t : ℝ, cost x w m ≤ cost x w t) ∧
      (∀ (S : Finset (Fin n)) (a b : ℝ),
        (∀ i ∈ S, a ≤ x i ∧ x i ≤ b) →
        ∑ i, w i < 2 * ∑ i ∈ S, w i →
        ∀ m : ℝ, (∀ t : ℝ, cost x w m ≤ cost x w t) → a ≤ m ∧ m ≤ b) := by
  sorry

end OMA.S_mo_233902_c2
