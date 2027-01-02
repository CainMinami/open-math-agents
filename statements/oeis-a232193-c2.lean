-- corrects: oeis-a232193
import Mathlib

/-!
https://oeis.org/A232193 (offset 1), using the formula of Alois P. Heinz.
Of the n! equiprobable permutations, A132393(n,i) have i cycles including
fixed points. Their conditional mean cycle length is n/i since the cycles
partition all n letters. Cancelling n gives the factor 1/(n-1)! below.
Marcus's printed conjecture uses the inclusive upper bound n.
-/
namespace OMA.S_oeis_a232193_c2
open Finset

def a232193 (n : ℕ) : ℤ :=
  ((∑ i ∈ range n, (n.stirlingFirst (i+1) : ℚ) / (i+1 : ℕ)) /
    (Nat.factorial (n-1) : ℚ)).num

/-- A002657, via the integral of the rising factorial expanded in powers. -/
def a002657 (k : ℕ) : ℤ :=
  (∑ j ∈ range (k+1), (k.stirlingFirst j : ℚ) / (j+1 : ℕ)).num

/-- A091137, the Hirzebruch numbers. -/
def a091137 (k : ℕ) : ℕ :=
  ∏ p ∈ (range (k+2)).filter Nat.Prime, p^(k/(p-1))

def partialSum (m : ℕ) : ℚ :=
  ∑ k ∈ range m, (a002657 k : ℚ) / a091137 k

theorem main : ∀ n : ℕ, 1 ≤ n → a232193 n = (partialSum (n+1)).num := by sorry

end OMA.S_oeis_a232193_c2
