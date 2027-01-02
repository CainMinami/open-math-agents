-- corrects: mo-131288
import Mathlib

namespace OMA.S_mo_131288_c2
open Metric Set
noncomputable section

/-!
MathOverflow 131288 (Axiom). A necessary and sufficient sampling criterion.
At each successive scale sample one arbitrary point. The discounted total
variation of every finite path must be witnessed, up to a fixed factor,
by a single pair of values at the starting scale. No extrema are assumed.
-/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def doubling {n : ℕ} (Ω : Set (E n)) (f : E n → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x r, 0 < r → ball x (2*r) ⊆ Ω →
    0 < diam (f '' ball x r) →
    Bornology.IsBounded (f '' ball x (2*r)) ∧
    diam (f '' ball x (2*r)) ≤ M * diam (f '' ball x r)

def sampling {n : ℕ} (Ω : Set (E n)) (f : E n → ℝ) : Prop :=
  ∃ q C : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ C ∧
    ∀ (x : E n) (r : ℝ) (N : ℕ), 0 < r → ball x (2^N*r) ⊆ Ω →
    (∃ a ∈ ball x r, ∃ b ∈ ball x r, f a ≠ f b) →
    ∀ y : ℕ → E n, (∀ i ≤ N, y i ∈ ball x (2^i*r)) →
    ∃ u ∈ ball x r, ∃ v ∈ ball x r,
      ∑ i ∈ Finset.range N, q^i * dist (f (y i)) (f (y (i+1))) ≤ C * dist (f u) (f v)

theorem main :
    ∀ (n : ℕ) (Ω : Set (E n)) (f : E n → ℝ),
      IsOpen Ω → Bornology.IsBounded Ω → ContinuousOn f Ω →
      (doubling Ω f ↔ sampling Ω f) := by sorry

end
end OMA.S_mo_131288_c2
