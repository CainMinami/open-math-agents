-- corrects: oeis-a347365
import Mathlib

/-!
OEIS https://oeis.org/A347365 and https://oeis.org/A074378.
We include the equivalence in the title alongside the two residue identities.
The partial sums starting at zero enumerate, in order and without omissions,
the halves of even triangular numbers. Indeed 4m = k(k+1) says that the
k-th triangular number is 2m. The residue identities are comments in the
entry and make no assertion about convergence of Collatz orbits.
-/

namespace OMA.S_oeis_a347365_c2

def a (n : ℕ) : ℤ := (n : ℤ) * (2 - (-1) ^ n)

def partialSum (n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), a i

theorem main :
    StrictMono partialSum ∧
    (∀ m : ℤ, (∃ n : ℕ, partialSum n = m) ↔
      ∃ k : ℕ, 4 * m = (k : ℤ) * (k + 1)) ∧
    (∀ n : ℕ, a (6 * n + 1) / 3 = 6 * (n : ℤ) + 1 ∧
      a (6 * n + 5) / 3 = 6 * (n : ℤ) + 5) := by sorry

end OMA.S_oeis_a347365_c2
