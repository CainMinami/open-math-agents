-- corrects: mo-77022
import Mathlib

/-!
Diophantine x^p+y^q=(x+y)^r, https://mathoverflow.net/questions/77022
Credit: @pankajarm
This is a partial answer: it completely solves the exponent families (p, 2, 2) and (2, q, 2)
for every exponent ≥ 2. For (p, q, r) = (p, 2, 2) the integer solutions are exactly x = 0 with y
arbitrary, or 2y = x^(p-1) - x; for each nonzero x there is exactly one such y (parity), and
symmetrically for (2, q, 2). The other exponent triples (p, q, r) are not covered.
-/

namespace OMA.S_mo_77022_c2

theorem main :
    (∀ (p : ℕ), 2 ≤ p → ∀ x y : ℤ,
      x ^ p + y ^ 2 = (x + y) ^ 2 ↔ x = 0 ∨ 2 * y = x ^ (p - 1) - x) ∧
    (∀ (p : ℕ), 2 ≤ p → ∀ x : ℤ, x ≠ 0 → ∃! y : ℤ, x ^ p + y ^ 2 = (x + y) ^ 2) ∧
    (∀ (q : ℕ), 2 ≤ q → ∀ x y : ℤ,
      x ^ 2 + y ^ q = (x + y) ^ 2 ↔ y = 0 ∨ 2 * x = y ^ (q - 1) - y) := by sorry

end OMA.S_mo_77022_c2
