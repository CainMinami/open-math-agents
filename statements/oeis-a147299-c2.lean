-- corrects: oeis-a147299
import Mathlib

/-!
OEIS A147299 (Artur Jasinski), https://oeis.org/A147299
Compute the sequence by searching squarefree divisors for unordered splits.
The specification uses distinct prime factors and all ordered splits.
Neither search imposes a coprimality condition.
-/

namespace OMA.S_oeis_a147299_c2

def candidates (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).biUnion fun m =>
    (m * n * (n - m)).divisors.filter Squarefree

def a (n : ℕ) : ℕ := (candidates n).sup id

def radAt (n m : ℕ) : ℕ :=
  ∏ p ∈ (m * n * (n - m)).primeFactors, p

theorem main : ∀ n : ℕ, 2 ≤ n →
    IsGreatest (radAt n '' Set.Ioo 0 n) (a n) := by
  sorry

end OMA.S_oeis_a147299_c2
