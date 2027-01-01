-- corrects: mo-260997
import Mathlib

/-!
For https://mathoverflow.net/questions/260997 we evaluate the symmetric group
case for arbitrary complex representations, in particular all irreducibles.
The input to the recurrence consists only of the shift matrices and the
matrices of transpositions. At stage m we left multiply by a sum of m+1
tensor matrices (including the identity). Thus the formula uses n factors
with n(n+1)/2 summands in total, independent of the n! permutations.
This counts terms, not scalar operations in the tensor space.
-/

namespace OMA.S_mo_260997_c2

open scoped Kronecker
open Equiv

/-- Insert successive points, in increasing order, into the permutation. -/
def insertPoints {n : ℕ} {A : Type} [Semiring A]
    (T : Perm (Fin n) → A) (X : A) : ℕ → A
  | 0 => X
  | m + 1 =>
    if hm : m < n then
      (∑ j ∈ Finset.Iic (⟨m, hm⟩ : Fin n), T (swap ⟨m, hm⟩ j)) *
        insertPoints T X m
    else insertPoints T X m

theorem main :
    ∀ (n : ℕ) (I J K : Type)
      [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
      (ρ : Perm (Fin n) →* Matrix I I ℂ)
      (τ : Perm (Fin n) →* Matrix J J ℂ)
      (υ : Perm (Fin n) →* Matrix K K ℂ) (h k : Perm (Fin n)),
    (Fintype.card (Perm (Fin n)) : ℂ)⁻¹ *
      (∑ g, (ρ g).trace * (τ (g * h)).trace * (υ (g * k)).trace) =
    (n.factorial : ℂ)⁻¹ *
      (insertPoints (fun s => (ρ s ⊗ₖ τ s) ⊗ₖ υ s)
        (((1 : Matrix I I ℂ) ⊗ₖ τ h) ⊗ₖ υ k) n).trace := by sorry

end OMA.S_mo_260997_c2
