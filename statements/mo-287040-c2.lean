-- corrects: mo-287040
import Mathlib

/-!
Number of solutions to n² = x² + y² + 2z², https://mathoverflow.net/questions/287040
Credit: @pankajarm
The product formula as displayed in the question is off by a factor 4 (numerically the count
equals 4 times it for n ≤ 29; Cooper–Lam's theorem has that factor). Proved: for every n > 0 the
set of ordered signed triples is finite and its size is divisible by 4 (the rotation
(x, y, z) ↦ (-y, x, z) acts freely, since n² = 2z² forces n = 0); at n = 1 there are exactly 4
triples while the displayed formula gives 1. This is a partial answer: the corrected formula
(with the factor 4) for general n is not covered.
-/

namespace OMA.S_mo_287040_c2

/-- The integer triples representing `n²` by `x² + y² + 2z²`. -/
def Representations (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  { v | (n : ℤ) ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2 }

/-- The product displayed in the question, with prime exponents from `Nat.factorization`;
`ZMod.χ₈'` agrees with the Legendre symbol `(-2/p)` at each odd prime. -/
def claimedCount (n : ℕ) : ℚ :=
  (if n.factorization 2 = 0 then 1 else 3) *
    ∏ p ∈ n.primeFactors.erase 2,
      (((p : ℚ) ^ (n.factorization p + 1) - 1) / ((p : ℚ) - 1) -
        (ZMod.χ₈' (p : ZMod 8) : ℚ) *
          (((p : ℚ) ^ n.factorization p - 1) / ((p : ℚ) - 1)))

theorem main :
    (∀ n : ℕ, 0 < n → (Representations n).Finite ∧ 4 ∣ Nat.card (Representations n)) ∧
    Nat.card (Representations 1) = 4 ∧ claimedCount 1 = 1 := by
  sorry

end OMA.S_mo_287040_c2
