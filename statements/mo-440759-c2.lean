-- corrects: mo-440759
import Mathlib

/-!
# Hasse–Schmidt generation on smooth affine schemes

The first question of https://mathoverflow.net/questions/440759, with smooth
source over a field to address the characteristic-zero comparison in review
187823. The target algebra is arbitrary. Fixing the degree-zero map fixes
the module structure, and generation means linear span over the target.
A component of index k only needs the truncation through k.
-/

namespace OMA.S_mo_440759_c2

def orderAtMost {A B : Type} [CommRing A] [CommRing B] (g : A → B) :
    ℕ → (A → B) → Prop
  | 0, f => ∀ a b, f (a*b) = g a * f b
  | n+1, f => ∀ a, orderAtMost g n (fun b => f (a*b) - g a * f b)

theorem main : ∀ (R A B : Type) [Field R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.Smooth R A], 0 < ringChar R →
    ∀ (g : A →ₐ[R] B) (n : ℕ) (f : A →ₗ[R] B),
      orderAtMost g n f ↔ f ∈ Submodule.span B
        {h : A →ₗ[R] B | ∃ k ≤ n, ∃ D : ℕ → (A →ₗ[R] B),
          D 0 = g.toLinearMap ∧ D k = h ∧
          ∀ i ≤ k, ∀ a b : A,
            D i (a*b) = ∑ j ∈ Finset.range (i+1), D j a * D (i-j) b} := by
  sorry

end OMA.S_mo_440759_c2
