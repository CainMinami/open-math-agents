-- corrects: oeis-a147301
import Mathlib

/-!
OEIS A147301 (https://oeis.org/A147301), offset 2.
The entry gives a definition and data, without a separate conjecture.
We verify the entire published table against the least-maximizer specification,
using the three-way gcd test in Artur Jasinski's Mathematica program.
-/

namespace OMA.S_oeis_a147301_c2

def rad (k : ℕ) : ℕ := k.primeFactors.prod id

def score (n m : ℕ) : ℕ := rad (m * n * (n - m))

def eligible (n m : ℕ) : Prop :=
  0 < m ∧ m < n ∧ Nat.gcd (Nat.gcd m n) (n - m) = 1

def leastMax (n m : ℕ) : Prop :=
  eligible n m ∧ ∀ k, eligible n k →
    score n k ≤ score n m ∧ (score n k = score n m → m ≤ k)

theorem main : ∃ a : ℕ → ℕ, (∀ n, 2 ≤ n → leastMax n (a n)) ∧
    (List.range' 2 76).map a =
      [1,1,1,2,1,2,3,2,3,5,5,6,3,2,5,7,7,6,7,10,7,10,11,11,11,13,13,14,13,
       14,15,14,15,13,17,15,17,17,19,19,19,21,21,22,17,21,19,23,21,22,23,23,
       23,26,23,26,23,29,29,30,29,29,31,31,31,33,33,34,33,34,35,35,35,37,37,38] := by sorry

end OMA.S_oeis_a147301_c2
