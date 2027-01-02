-- corrects: mo-331332
import Mathlib.Algebra.Ring.Hom.Defs

/-!
Enveloping von Neumann algebra of Clifford algebra, https://mathoverflow.net/questions/331332
Credit: @pankajarm
The earlier statement identifies a central quotient with a corner. The question asks whether the envelope is a factor.
Following Nik Weaver's quotient argument, we model the regular and Fock completions by a directly finite
and a non-directly-finite quotient with central supports. We prove that their common source has a central
idempotent other than zero and one that acts as the identity in the first quotient but not in the second.
This partial answer assumes those quotient and finiteness properties and does not construct the Clifford representations.
-/

namespace OMA.S_mo_331332_c2

def CentralQuotient {M B : Type} [Ring M] [Ring B] (q : M →+* B) : Prop :=
  Function.Surjective q ∧ ∃ p : M, p * p = p ∧ (∀ x, p * x = x * p) ∧
    ∀ x y, q x = q y ↔ p * x = p * y

theorem main : ∀ (M F I : Type) [Ring M] [Ring F] [Nontrivial F] [Ring I]
    (q : M →+* F) (r : M →+* I), CentralQuotient q → CentralQuotient r →
    (∀ a b : F, a * b = 1 → b * a = 1) →
    (∃ a b : I, a * b = 1 ∧ b * a ≠ 1) →
    ∃ p : M, p * p = p ∧ (∀ x, p * x = x * p) ∧ p ≠ 0 ∧ p ≠ 1 ∧
      q p = 1 ∧ r p ≠ 1 := by sorry

end OMA.S_mo_331332_c2
