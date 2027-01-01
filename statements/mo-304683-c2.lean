-- corrects: mo-304683
import Mathlib

namespace OMA.S_mo_304683_c2
open scoped ContDiff Manifold
open Filter Topology

/-!
MathOverflow 304683. Does the proposed justification work for each fixed smooth
evolution under the stated assumptions? Generic means residual in the uniform
topology on continuous scalar observations. This is distinct from varying the
dynamics and observable jointly. The forward window starts at x, so the next
unseen sample has index 2m+1. We use a single hidden layer with ReLU activation.
-/
def delay {M : Type} [TopologicalSpace M] (m : ℕ) (f : M → M) (φ : C(M, ℝ))
    (x : M) (i : Fin (2*m+1)) : ℝ := φ (f^[i.val] x)

def justified {M : Type} [TopologicalSpace M] (m : ℕ) (f : M → M) (φ : C(M, ℝ)) : Prop :=
  IsEmbedding (delay m f φ) ∧
  ∃ g : C(Set.range (delay m f φ), ℝ),
    (∀ x, g ⟨delay m f φ x, x, rfl⟩ = φ (f^[2*m+1] x)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a b : Fin n → ℝ)
      (w : Fin n → Fin (2*m+1) → ℝ) (c : ℝ),
      ∀ y : Set.range (delay m f φ),
        |g y - (c + ∑ j, a j * max 0 (b j + ∑ i, w j i * y.val i))| < ε

theorem main : ∀ (m : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E], Module.finrank ℝ E = m →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (f : M → M),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f →
      ∀ᶠ φ : C(M, ℝ) in residual _, justified m f φ := by sorry

end OMA.S_mo_304683_c2
