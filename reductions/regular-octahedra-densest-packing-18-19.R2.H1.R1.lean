import OMAReductions.R_regular_octahedra_densest_packing_18_19_R2

-- Reduction regular-octahedra-densest-packing-18-19.R2.H1.R1 of step regular-octahedra-densest-packing-18-19.R2.H1
-- Splits the finite cube packing upper bound (density <= 18/19) into:
--   H1: at most one octahedron fits in the cube (subsingleton G), where width >= 2/sqrt(3) gives (18/19)*L^3 >= 48/(19*sqrt(3)) > 4/3 = vol(O);
--   H2: at least two distinct octahedra in the cube.

namespace OMA.R_regular_octahedra_densest_packing_18_19_R2_H1_R1

open OMA.S_regular_octahedra_densest_packing_18_19 MeasureTheory
open scoped ENNReal

/-- Single-octahedron (or empty) packing inside a cube of side L. -/
def H1 : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (u : E3) (G : Set (E3 ≃ᵢ E3)),
    G.Subsingleton → G.Finite → IsPacking G →
    (∀ f ∈ G, ∀ x ∈ f '' octahedron, ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + L) →
    volume (⋃ f ∈ G, f '' octahedron) ≤ ENNReal.ofReal ((18 / 19 : ℝ) * L ^ 3)

/-- Packing of at least two distinct octahedra inside a cube of side L. -/
def H2 : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ (u : E3) (G : Set (E3 ≃ᵢ E3)),
    G.Nontrivial → G.Finite → IsPacking G →
    (∀ f ∈ G, ∀ x ∈ f '' octahedron, ∀ i : Fin 3, u i ≤ x i ∧ x i ≤ u i + L) →
    volume (⋃ f ∈ G, f '' octahedron) ≤ ENNReal.ofReal ((18 / 19 : ℝ) * L ^ 3)

theorem main : H1 → H2 → OMA.R_regular_octahedra_densest_packing_18_19_R2.H1 := by
  intro h1 h2 L hL u G hfin hpack hbox
  rcases G.subsingleton_or_nontrivial with hs | hn
  · exact h1 L hL u G hs hfin hpack hbox
  · exact h2 L hL u G hn hfin hpack hbox

end OMA.R_regular_octahedra_densest_packing_18_19_R2_H1_R1
