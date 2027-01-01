-- corrects: oeis-a058227
import Mathlib

/-!
OEIS A058227 (S. Bujnowski), https://oeis.org/A058227
We interpret the parameters (2n²+2n+1, 2n+1) as the undirected double-loop
circulant with steps ±1 and ±(2n+1). Translation allows any start to be
represented by zero. We follow the literal "all simple (loopless) paths"
in the name, without imposing shortestness. This distinction matters
even for the first published term. At n = 0 there is only one vertex.
-/

namespace OMA.S_oeis_a058227_c2

def order (n : ℕ) : ℕ := 2 * n ^ 2 + 2 * n + 1

/-- The vertices after the start must be distinct and avoid zero.
Each successive pair must be joined by one of the four cyclic steps. -/
def paths (n k : ℕ) : Finset (Fin k → Fin (order n)) :=
  Finset.univ.filter fun p =>
    (∀ i, (p i).val ≠ 0) ∧
    (∀ i j, p i = p j → i = j) ∧
    (∀ i : Fin k,
      let x := if h : 0 < i.val then (p ⟨i.val - 1, by omega⟩).val else 0
      let y := (p i).val
      (x + 1) % order n = y ∨ (y + 1) % order n = x ∨
      (x + (2 * n + 1)) % order n = y ∨ (y + (2 * n + 1)) % order n = x)

/-- Count each edge occurrence once per path. A simple path visits
at most the entire vertex set, hence has fewer than order n edges. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (order n), k * (paths n k).card

/-- Sean A. Irvine's three conjectures. -/
theorem main :
    (∀ n : ℕ, a n = 4 * ∑ k ∈ Finset.Icc 1 n, k * (2 ^ k - 1)) ∧
    (∀ n : ℕ, (a n : ℤ) = (8 * n - 8) * 2 ^ n - 2 * n ^ 2 - 2 * n + 8) ∧
    a 0 = 0 ∧ (∀ n : ℕ, 1 ≤ n → a n = a (n - 1) + 4 * n * (2 ^ n - 1)) := by
  sorry

end OMA.S_oeis_a058227_c2
