-- corrects: mo-289153
import Mathlib

/-!
MathOverflow 289153 asks how to carry out the density argument for similarity
to the transpose. Does convergence of a diagonalizable approximation suffice
to choose conjugators with a subsequence converging to an invertible conjugator?
The approximation is given, but the conjugators are completely free to choose.
A negative answer leaves open the use of specially constructed approximations.
-/

namespace OMA.S_mo_289153_c2

open Filter Topology Matrix

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ),
    Tendsto A atTop (𝓝 M) →
    (∀ k, ∃ (S : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
      IsUnit S ∧ A k * S = S * diagonal d) →
    ∃ (P : ℕ → Matrix (Fin n) (Fin n) ℂ) (φ : ℕ → ℕ)
      (Q : Matrix (Fin n) (Fin n) ℂ),
      (∀ k, IsUnit (P k) ∧ (P k)⁻¹ * A k * P k = (A k)ᵀ) ∧
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) ∧
      IsUnit Q ∧ Q⁻¹ * M * Q = Mᵀ := by sorry

end OMA.S_mo_289153_c2
