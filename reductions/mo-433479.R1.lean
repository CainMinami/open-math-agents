import OMAStatements.S_mo_433479

-- Reduction mo-433479.R1 of Is "Escherian metamorphosis" always possible?
-- Credit: @adavidzh

namespace OMA.R_mo_433479_R1
open OMA.S_mo_433479
open MeasureTheory

/-- First half. -/
def H1 : Prop :=
  ∀ (A B : Set Plane) (ε : ℝ), A.Nonempty → IsTile A → IsTile B → 0 < ε →
      ∃ (shapes : Finset (Set Plane)) (placements : Set Placement),
        IsTiling shapes placements ∧
        (∀ p ∈ placements, ∀ x ∈ p.image, x 0 < 0 → p.shape = A) ∧
        (∃ N : ℝ, ∀ p ∈ placements, ∀ x ∈ p.image, N < x 0 → p.shape = B) ∧
        ∀ p ∈ placements, ∀ q ∈ placements, (p.image ∩ q.image).Nonempty →
          Metric.hausdorffDist p.shape q.shape <
            ε * (((volume p.shape).toReal + (volume q.shape).toReal) / 2)

/-- Second half. -/
def H2 : Prop :=
  ∀ (A B : Set Plane) (ε : ℝ), ¬ A.Nonempty → IsTile A → IsTile B → 0 < ε →
      ∃ (shapes : Finset (Set Plane)) (placements : Set Placement),
        IsTiling shapes placements ∧
        (∀ p ∈ placements, ∀ x ∈ p.image, x 0 < 0 → p.shape = A) ∧
        (∃ N : ℝ, ∀ p ∈ placements, ∀ x ∈ p.image, N < x 0 → p.shape = B) ∧
        ∀ p ∈ placements, ∀ q ∈ placements, (p.image ∩ q.image).Nonempty →
          Metric.hausdorffDist p.shape q.shape <
            ε * (((volume p.shape).toReal + (volume q.shape).toReal) / 2)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_433479.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A B ε
  by_cases hc : A.Nonempty
  · exact @h1 A B ε hc
  · exact @h2 A B ε hc

end OMA.R_mo_433479_R1
