import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R3

-- Reduction BingBorsuk.bing_borsuk_conjecture.R3.H2.R1 of step BingBorsuk.bing_borsuk_conjecture.R3.H2
-- Credit: @adavidzh


namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R3_H2_R1

open BingBorsuk
open scoped Manifold
open TopologicalSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X], n % 2 = 0 → n % 2 ≠ 0 → HasLebesgueCoveringDimensionEq X n → Nonempty (ChartedSpace (Fin n → ℝ) X)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [MetrizableSpace X] [HomogeneousSpace X] [IsAbsoluteNeighborhoodRetract X], n % 2 ≠ 0 → n % 2 ≠ 0 → HasLebesgueCoveringDimensionEq X n → Nonempty (ChartedSpace (Fin n → ℝ) X)

theorem main : H1 → H2 →
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n X _inst2 _inst3 _inst4 _inst5
  by_cases hc : n % 2 = 0
  · exact @h1 n X _inst2 _inst3 _inst4 _inst5 hc
  · exact @h2 n X _inst2 _inst3 _inst4 _inst5 hc

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R3_H2_R1
