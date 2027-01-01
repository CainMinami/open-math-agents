-- corrects: mo-414650
import Mathlib

namespace OMA.S_mo_414650_c2

/-- Nonsingular ternary matrices whose distinct rows are orthogonal. -/
def OrthogonalTernary (n : ℕ) :=
  {A : Matrix (Fin n) (Fin n) ℚ //
    (∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
    A.det ≠ 0 ∧ ∀ i j, i ≠ j → ∑ k, A i k * A j k = 0}

/-- One simultaneous choice of row and column permutations and sign changes. -/
def SignedPermutation {n : ℕ} (A B : OrthogonalTernary n) : Prop :=
  ∃ (p q : Equiv.Perm (Fin n)) (s t : Fin n → ℚ),
    (∀ i, s i = 1 ∨ s i = -1) ∧ (∀ j, t j = 1 ∨ t j = -1) ∧
    ∀ i j, B.val i j = s i * A.val (p i) (q j) * t j

/-- An upper bound for the number of classes under independent signed
row and column permutations. Orthogonality reduces the number of ternary
coordinates needed for successive rows to n, n-1, ..., 1. -/
theorem main :
    ∀ n : ℕ, Nat.card (Quot (@SignedPermutation n)) * (n.factorial * 2 ^ n) ≤
      3 ^ (n * (n + 1) / 2) := by
  sorry

end OMA.S_mo_414650_c2
