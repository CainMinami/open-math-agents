-- corrects: mo-330474
import Mathlib

/-!
Self-similar lattices, https://mathoverflow.net/questions/330474
We answer the request for further examples by exhibiting the cubic lattice in
dimension four. The image of the integer grid under a linear automorphism
parametrizes full-rank lattices. The image in the last clause is automatically
a sublattice since the scale is positive and the rotation is orthogonal.
-/
namespace OMA.S_mo_330474_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def grid (d : ℕ) : Set (E d) := {x | ∀ i, ∃ z : ℤ, x i = (z : ℝ)}

def SelfSimilar {d : ℕ} (L : Set (E d)) : Prop :=
  (∃ A : E d ≃ₗ[ℝ] E d, L = A '' grid d) ∧
  (∃ u ∈ L, ‖u‖ = 1) ∧
  (∀ x ∈ L, x ≠ 0 → 1 ≤ ‖x‖) ∧
  ∀ p ∈ L, p ≠ 0 → ∃ R : E d ≃ₗᵢ[ℝ] E d,
    let L' := (fun x => ‖p‖ • R x) '' L
    p ∈ L' ∧ L' ⊆ L

theorem main : SelfSimilar (grid 4) := by sorry

end OMA.S_mo_330474_c2
