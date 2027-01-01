-- corrects: oeis-a284845
import Mathlib

/-!
OEIS A284845 (Enrique Navarrete), conjecture of R. J. Mathar.
https://oeis.org/A284845 and https://oeis.org/A277609
We encode a word by its inverse permutation, sending each zero-based label
to its position. Only position addition wraps around the circle.
-/

namespace OMA.S_oeis_a284845_c2

/-- The fourth column of Euler's difference table at indices m ≥ 4. -/
def A277609 (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (m - 3 + 1),
    (-1 : ℤ)^j * (Nat.choose (m - 3) j : ℤ) * (Nat.factorial (m - j) : ℤ)

/-- The directed adjacency from label i to label i + 4. -/
def edge (n : ℕ) (p : Equiv.Perm (Fin (n + 4))) (i : ℕ) : Prop :=
  ∃ h : i < n, p ⟨i + 4, by omega⟩ = p ⟨i, by omega⟩ + 1

noncomputable def A284845 (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Equiv.Perm (Fin (n + 4)) =>
    ∀ i ∈ Finset.range n, ¬ edge n p i).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (A284845 n : ℤ) = ((n + 4 : ℕ) : ℤ) * A277609 (n + 3) := by sorry

end OMA.S_oeis_a284845_c2
