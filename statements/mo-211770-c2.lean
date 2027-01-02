-- corrects: mo-211770
import Mathlib

/-!
# Homotopy lifting for orbit maps of compact topological groups on Hausdorff spaces

Source: https://mathoverflow.net/questions/211770
Credit: @yhay81 (corrected edition).

The parent statement mo-211770 asked whether the orbit map g ↦ g +ᵥ x₀ : G → X has the
homotopy lifting property for an arbitrary transitive effective continuous action of a
topological group G on a topological space X, without assuming compactness of G or
Hausdorffness of X. Its accepted disproof exploited G = ℤ (discrete) acting on X = ULift ℤ
with the indiscrete topology ⊤.

As noted in the MathOverflow 211770 answer (citing Steenrod, *The Topology of Fibre Bundles*,
Part I, §§7.3–7.4), when G is compact and X is Hausdorff the orbit map factors through a
homeomorphism G / G_{x₀} ≃ₜ X. This corrected edition states the homotopy lifting property
for the orbit map g ↦ g +ᵥ x₀:
1. for every continuous transitive free action of a compact topological group G on a
   Hausdorff space X; and
2. for every continuous transitive effective action of a compact abelian topological group G
   on a Hausdorff space X.

Not covered: non-free actions with nontrivial stabilizer G_{x₀} (where G → G / G_{x₀}
requires local sections, e.g. Lie groups) and non-compact proper actions.
-/

namespace OMA.S_mo_211770_c2

open scoped unitInterval

theorem main :
    (∀ (G X : Type) [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [AddAction G X] [ContinuousVAdd G X],
      (∀ x y : X, ∃ g : G, g +ᵥ x = y) →
      (∀ g h : G, ∀ x : X, g +ᵥ x = h +ᵥ x → g = h) →
      ∀ (x₀ : X) (Y : Type) [TopologicalSpace Y] (a : C(Y, G)) (H : C(Y × I, X)),
      (∀ y, a y +ᵥ x₀ = H (y, 0)) →
      ∃ L : C(Y × I, G), (∀ y, L (y, 0) = a y) ∧
        ∀ y t, L (y, t) +ᵥ x₀ = H (y, t)) ∧
    (∀ (G X : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
      [TopologicalSpace X] [T2Space X] [AddAction G X] [ContinuousVAdd G X],
      (∀ x y : X, ∃ g : G, g +ᵥ x = y) →
      (∀ g h : G, (∀ x : X, g +ᵥ x = h +ᵥ x) → g = h) →
      ∀ (x₀ : X) (Y : Type) [TopologicalSpace Y] (a : C(Y, G)) (H : C(Y × I, X)),
      (∀ y, a y +ᵥ x₀ = H (y, 0)) →
      ∃ L : C(Y × I, G), (∀ y, L (y, 0) = a y) ∧
        ∀ y t, L (y, t) +ᵥ x₀ = H (y, t)) := by
  sorry

end OMA.S_mo_211770_c2
