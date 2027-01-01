-- corrects: mo-431768
import Mathlib

/-!
# Equality in the Grothendieck comparison
https://mathoverflow.net/questions/431768

We maximize real parts over either field. A common phase on the right
makes this equivalent to maximizing moduli. Conjugating the left signs
just reparametrizes their unit spheres. We use coordinates since every
finite family in a Hilbert space lies in a finite dimensional subspace.

Equality of maxima is expressed by a scalar configuration dominating
every vector configuration. Dimension one includes all scalar competitors.
The criterion is positive semidefiniteness of a single block quadratic
form with diagonal weights determined by the phases and off-diagonal
block -M. Its test variables are unrestricted scalars.
-/

namespace OMA.S_mo_431768_c2
open scoped ComplexConjugate
open RCLike
noncomputable section

variable {𝕂 : Type} [RCLike 𝕂] {m n : ℕ}

def entry (a x y : 𝕂) : ℝ := re (a * conj x * y)

def equalMax (M : Fin m → Fin n → 𝕂) : Prop :=
  ∃ (s : Fin m → 𝕂) (t : Fin n → 𝕂), (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
    ∀ (d : ℕ) (x : Fin m → Fin d → 𝕂) (y : Fin n → Fin d → 𝕂),
      (∀ i, ∑ k, ‖x i k‖ ^ 2 = 1) → (∀ j, ∑ k, ‖y j k‖ ^ 2 = 1) →
      (∑ i, ∑ j, ∑ k, entry (M i j) (x i k) (y j k)) ≤
        ∑ i, ∑ j, entry (M i j) (s i) (t j)

def blockTerm (a s t u v : 𝕂) : ℝ :=
  entry a s t * (‖u‖ ^ 2 + ‖v‖ ^ 2) - 2 * entry a u v

theorem main : ∀ (𝕂 : Type) [RCLike 𝕂] (m n : ℕ) (M : Fin m → Fin n → 𝕂),
    equalMax M ↔
      ∃ (s : Fin m → 𝕂) (t : Fin n → 𝕂), (∀ i, ‖s i‖ = 1) ∧ (∀ j, ‖t j‖ = 1) ∧
        ∀ (u : Fin m → 𝕂) (v : Fin n → 𝕂),
          0 ≤ ∑ i, ∑ j, blockTerm (M i j) (s i) (t j) (u i) (v j) := by sorry

end
end OMA.S_mo_431768_c2
