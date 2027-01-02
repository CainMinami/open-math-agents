-- corrects: mo-262348
import Mathlib.Init

/-!
Cyclic ADE coinvariant monomials, https://mathoverflow.net/questions/262348
Credit: @pankajarm
Partial answer following Jason Starr's cyclic case. For the diagonal cyclic
action of order n with weights 1 and −1 we model a monomial by its two
exponents. Among monomials not divisible by a positive-degree invariant, weight
zero gives only the constant, and each weight 0 < k < n gives x^k and y^(n−k).
This is a monomial calculation, without a construction of the quotient
representation or a treatment of noncyclic subgroups.
-/

namespace OMA.S_mo_262348_c2

def survives (n i j : Nat) : Prop :=
  ¬ ∃ r s : Nat, r ≤ i ∧ s ≤ j ∧ 0 < r + s ∧ r % n = s % n

def weight (n i j k : Nat) : Prop := i % n = (j + k) % n

theorem main : ∀ n k : Nat, 0 < n → k < n → ∀ i j : Nat,
    survives n i j ∧ weight n i j k ↔
      (i = k ∧ j = 0) ∨ (0 < k ∧ i = 0 ∧ j = n-k) := by sorry

end OMA.S_mo_262348_c2
