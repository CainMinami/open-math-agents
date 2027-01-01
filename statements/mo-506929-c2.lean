-- corrects: mo-506929
import Mathlib

/-!
Glacier, MathOverflow 506929 (CC BY-SA 4.0), https://mathoverflow.net/questions/506929.
The list a records the multiplicities of the distinct primes. Distributing each
prime's copies independently into j labelled slots allows factors equal to one.
Inclusion-exclusion removes empty slots to give H. The sign (-1)^(k+j)
equals (-1)^(k-j) for j ≤ k.

For N = Ω(n), tabulate weights from j = N down to 1, starting with zero
at N+1. Each step needs just one binomial coefficient, a division and a
subtraction. The same table works for every multiplicity profile of total N.
This eliminates the inner inclusion-exclusion sum without Stirling or
Bernoulli numbers.
-/
namespace OMA.S_mo_506929_c2
open Finset

def slots (a : List ℕ) (j : ℕ) : ℚ :=
  (a.map fun r => (Nat.multichoose j r : ℚ)).prod

def orderedCount (a : List ℕ) (k : ℕ) : ℚ :=
  ∑ j ∈ range (k+1), (-1 : ℚ)^(k+j) * k.choose j * slots a j

def value (a : List ℕ) : ℚ :=
  ∑ k ∈ range a.sum, (-1 : ℚ)^k * orderedCount a (k+1) / (k+2)

def weight (N j : ℕ) : ℚ :=
  if j ≤ N then ((N+1).choose (j+1) : ℚ) / (j+1) - weight N (j+1)
  else 0
termination_by N+1-j

theorem main :
    ∀ a : List ℕ, (∀ r ∈ a, 0 < r) → 1 < a.length → a.length < a.sum →
      value a = ∑ j ∈ range a.sum, (-1 : ℚ)^j * slots a (j+1) * weight a.sum (j+1) := by
  sorry

end OMA.S_mo_506929_c2
