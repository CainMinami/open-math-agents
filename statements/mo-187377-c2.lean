-- corrects: mo-187377
import Mathlib

/-!
MathOverflow 187377, Mathlover. A signed sum formula for the square Euler product.
For each t = 10i+1, the indices 3t, 4t, 5t have distinct final digits.
The two choices giving weight 25t² cancel. The six surviving terms have
weights 0,9,16,34,41,50 times t² and signs +,-,-,+,+,-.
The sum is given coefficientwise as a formal series, with no analytic assumptions.
-/
namespace OMA.S_mo_187377_c2

open Polynomial Finset

def scale (i : ℕ) : ℕ := 10 * i + 1

def groupIndices (r : ℕ) : Finset ℕ :=
  ((univ : Finset (Fin r)).image fun i => 3 * scale i.val) ∪
  ((univ : Finset (Fin r)).image fun i => 4 * scale i.val) ∪
  ((univ : Finset (Fin r)).image fun i => 5 * scale i.val)

def weight : Fin 6 → ℕ := ![0, 9, 16, 34, 41, 50]
def signTerm : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]

def signedSum (n : ℕ) : ℤ :=
  let r := n / 50
  ∑ s ∈ (Icc 1 n \ groupIndices r).powerset,
    ∑ a : Fin r → Fin 6,
      if n = (∑ k ∈ s, k ^ 2) + ∑ i, weight (a i) * scale i.val ^ 2
      then (-1 : ℤ) ^ s.card * ∏ i, signTerm (a i)
      else 0

/-- The product equals ∑ n, signedSum n • X^n, in the sense of stable coefficients. -/
theorem main : ∀ n M : ℕ, n ≤ M →
    (∏ k ∈ Icc 1 M, (1 - X ^ (k ^ 2) : ℤ[X])).coeff n = signedSum n := by sorry

end OMA.S_mo_187377_c2
