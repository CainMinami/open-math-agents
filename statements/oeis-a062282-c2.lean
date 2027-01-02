-- corrects: oeis-a062282
import Mathlib

/-!
John Keith's identity for https://oeis.org/A062282 (offset zero).
We use the formula in https://oeis.org/A008290 for the rencontres triangle.
Mathlib computes the derangement numbers by D(0)=1, D(1)=0 and
D(m+2)=(m+1)(D(m)+D(m+1)), independently of the permutation count below.
-/

namespace OMA.S_oeis_a062282_c2

def fixedSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => σ i = i

def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Even (fixedSet σ).card).card

def T (n k : ℕ) : ℕ := n.choose k * numDerangements (n - k)

def chiEven (k : ℕ) : ℕ := 1 - k % 2

theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.range (n + 1), T n k * chiEven k := by
  sorry

end OMA.S_oeis_a062282_c2
