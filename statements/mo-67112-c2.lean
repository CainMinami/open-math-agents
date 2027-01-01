-- corrects: mo-67112
import Mathlib

/-!
A positive structural answer to https://mathoverflow.net/questions/67112.

The continuous circle characters, with pointwise multiplication, are determined
by the underlying space. More precisely, pullback along any homeomorphism gives
an isomorphism after removing a continuous real phase. This describes the
character group even for nonabelian groups, where characters see the maximal
Hausdorff abelian quotient. No compatibility with multiplication is assumed
of the homeomorphism.
-/

namespace OMA.S_mo_67112_c2

theorem main : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [ConnectedSpace H] [T2Space H] (e : G ≃ₜ H),
    ∃ Φ : ContinuousMonoidHom H Circle ≃* ContinuousMonoidHom G Circle,
      ∀ χ, ∃ u : C(G, ℝ), ∀ x, χ (e x) = Φ χ x * Circle.exp (u x) := by
  sorry

end OMA.S_mo_67112_c2
