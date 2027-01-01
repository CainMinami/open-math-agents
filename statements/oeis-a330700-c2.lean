-- corrects: oeis-a330700
import Mathlib

/-!
Stefano Spezia's conjectures at https://oeis.org/A330700.
The matrix of order n corresponds to sequence index n - 1.
We express exterior traces as sums of principal minors.
-/
namespace OMA.S_oeis_a330700_c2

def a (n : ℕ) : ℤ := ((n : ℤ) - 1) * n * (2 * (n : ℤ)^2 + 4 * n - 1) / 6

/-- Zero-based entries. The leading n by n block is M(n). -/
def M (i j : ℕ) : ℤ :=
  if i + 1 < 3 ∨ j + 1 < 3 then ((i : ℤ) + 1) * ((j : ℤ) + 1)
  else 2 * (((i : ℤ) + 1) + ((j : ℤ) + 1)) - 4

def e2 (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, (M i i * M j j - M i j * M j i)

def exteriorTrace (n k : ℕ) : ℤ :=
  ∑ s ∈ (Finset.range n).powersetCard k,
    (Matrix.of fun i j : ↥s => M i.val j.val).det

theorem main : (∀ n : ℕ, 1 < n → a (n - 1) = |e2 n|) ∧
    (∀ n k : ℕ, 2 < k → exteriorTrace n k = 0) := by sorry

end OMA.S_oeis_a330700_c2
