-- corrects: mo-289153-c2
import Mathlib

/-!
The question at https://mathoverflow.net/questions/289153 asks how to complete
a density argument for similarity to the transpose. The approximation can be
chosen together with its conjugators. The universal assertion about prescribed
approximations in mo-289153-c2 leaves this existence question open. Here each
matrix admits a diagonalizable approximation whose conjugators have a
subsequence converging to an invertible conjugator at the limit.

The construction can use the invariant bilinear forms from mo-289153.
-/

namespace OMA.S_mo_289153_c3

open Filter Topology Matrix

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
    ∃ (A P : ℕ → Matrix (Fin n) (Fin n) ℂ) (φ : ℕ → ℕ)
      (Q : Matrix (Fin n) (Fin n) ℂ),
      Tendsto A atTop (𝓝 M) ∧
      (∀ k, ∃ (S : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ),
        IsUnit S ∧ A k * S = S * diagonal d) ∧
      (∀ k, IsUnit (P k) ∧ (P k)⁻¹ * A k * P k = (A k)ᵀ) ∧
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 Q) ∧
      IsUnit Q ∧ Q⁻¹ * M * Q = Mᵀ := by sorry

end OMA.S_mo_289153_c3
