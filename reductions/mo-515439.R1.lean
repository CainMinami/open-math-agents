import OMAStatements.S_mo_515439

-- Reduction mo-515439.R1 of What is the status of the Bing-Borsuk conjecture in dimensions n>5?
-- Credit: @adavidzh

namespace OMA.R_mo_515439_R1
open OMA.S_mo_515439

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 6 ≤ n →
    ∀ (X : Type) [MetricSpace X] [CompactSpace X], Nonempty X →
      (∀ x y : X, ∃ e : X ≃ₜ X, e x = y) →
      IsANR X → CoveringDimLE X n → (∀ m < n, ¬ CoveringDimLE X m) →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 6 ≤ n →
    ∀ (X : Type) [MetricSpace X] [CompactSpace X], Nonempty X →
      (∀ x y : X, ∃ e : X ≃ₜ X, e x = y) →
      IsANR X → CoveringDimLE X n → (∀ m < n, ¬ CoveringDimLE X m) →
      Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_515439.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_mo_515439_R1
