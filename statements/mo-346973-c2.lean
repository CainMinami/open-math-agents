-- corrects: mo-346973
import Mathlib

/-!
An effective lower bound for the nonzero Fermat difference.
For a positive modulus m, use the smallest absolute value of a nonzero
integer congruent to x^n modulo m. Only a single modular power is needed
per term. The bound can grow even on primitive triples with c largest.
For example, take a = t odd and greater than one, b = t+1, c = 3t+1.
Then t^n is congruent to t modulo 2t, so the first term gives t.

https://mathoverflow.net/questions/346973
-/

namespace OMA.S_mo_346973_c2

def residueBound (x : ℕ) (n : ℕ) (m : ℤ) : ℤ :=
  let r := (x : ℤ)^n % m
  if r = 0 then m else min r (m - r)

theorem main : ∀ a b c n : ℕ, 2 < n → a ≠ b → a ≠ c → b ≠ c →
    a^n + b^n ≠ c^n →
    max (residueBound a n |(c : ℤ) - b|) (residueBound b n |(c : ℤ) - a|) ≤
      |(a : ℤ)^n + (b : ℤ)^n - (c : ℤ)^n| := by sorry

end OMA.S_mo_346973_c2
