-- corrects: oeis-a203518-c2
import Mathlib

/-!
The comment at https://oeis.org/A203518 names A000178(n). The quotient
data and program at https://oeis.org/A203520 instead use A000178(n-1):
A203518 starts at index 1 and A000178 starts at index 0.
The literal index and the matching term numbers give different divisibility
claims. The preceding edition states only the matching-term conjecture.
Here both claims are stated in full and both are refuted.
-/
namespace OMA.S_oeis_a203518_c3

def a (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j,
    (Nat.fib (i + 2) + Nat.fib (j + 2))

def sf (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (n + 1), i.factorial

theorem main :
    (¬ ∀ n : ℕ, 1 ≤ n → sf n ∣ a n) ∧
    (¬ ∀ n : ℕ, 1 ≤ n → sf (n - 1) ∣ a n) := by
  sorry

end OMA.S_oeis_a203518_c3
