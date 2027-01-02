-- corrects: oeis-a344186
import Mathlib

namespace OMA.S_oeis_a344186_c2

open Polynomial
abbrev Binary := Polynomial (ZMod 2)

/-- A344142 minimizes weight, then the integer encoded by the coefficients. -/
def Selected (n : ℕ) (p : Binary) : Prop :=
  p.natDegree = n ∧ Irreducible p ∧ ∀ q : Binary, q.natDegree = n → Irreducible q →
    (p.support.card < q.support.card ∨
      (p.support.card = q.support.card ∧
        (∑ i ∈ p.support, 2 ^ i : ℕ) ≤ ∑ i ∈ q.support, 2 ^ i))

/-- A344186 removes the leading monomial. In characteristic two the product
over the set bits of m is exactly (1 + X^k)^m by Frobenius. The odd part
r > 1 excludes precisely the powers of two among positive exponents. -/
theorem main : ∀ (n e r k : ℕ) (p : Binary), 0 < n → Odd r → 1 < r → Odd k →
    Selected n p → p - X ^ n ≠ (1 + X ^ k) ^ (2 ^ e * r) := by sorry

end OMA.S_oeis_a344186_c2
