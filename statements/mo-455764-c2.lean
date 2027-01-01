-- corrects: mo-455764
import Mathlib

/-!
For a finite tensor presentation the kernel is parametrized by sub-bimodules
of finite powers of A and their left orthogonals. Stability is tested
only on a chosen generating set S. In finite dimension, one can start with
the span of b and close under these left and right multiplications until
the dimension stops increasing, then test orthogonality on a basis. Over a domain, failure of
faithfulness is already witnessed by an alternating tensor of length two.
This includes domains with centre K, without any finiteness assumptions.
-/
namespace OMA.S_mo_455764_c2
open scoped TensorProduct
open MulOpposite

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A]
      (φ : TensorProduct K A Aᵐᵒᵖ →ₐ[K] Module.End K A),
    (∀ (a b x : A), φ (a ⊗ₜ[K] op b) x = a * x * b) →
    (∀ (S : Set A), Algebra.adjoin K S = ⊤ → ∀ (n : ℕ) (a b : Fin n → A),
      (∑ i, a i ⊗ₜ[K] op (b i)) ∈ RingHom.ker φ.toRingHom ↔
      ∃ M : Submodule K (Fin n → A), b ∈ M ∧
        (∀ v ∈ M, ∀ r ∈ S, (fun i => r * v i) ∈ M ∧ (fun i => v i * r) ∈ M) ∧
        ∀ v ∈ M, ∑ i, a i * v i = 0) ∧
    (NoZeroDivisors A → (¬ Function.Injective φ ↔
      ∃ a b : A, a ⊗ₜ[K] op b - b ⊗ₜ[K] op a ≠ 0 ∧
        ∀ x : A, a * x * b = b * x * a)) := by sorry
end OMA.S_mo_455764_c2
