-- corrects: oeis-a283644
import Mathlib

/-!
# OEIS A283644, Rule 694
https://oeis.org/A283644

Coordinates are absolute distances from the axes. Reflection preserves the seed
and the von Neumann rule, so at either axis the two opposite neighbors in that
direction coincide in these coordinates. The cell at distance x to the left
of the origin contributes the decimal place 10^x.

The corrected denominator is (1-X²)(1-10⁸X⁸). The numerator is specified
by its coefficients, including the exceptional term at degree 15.
-/
namespace OMA.S_oeis_a283644_c2

def inward : ℕ → ℕ
  | 0 => 1
  | i+1 => i

def rule (c l r b t : Bool) : Bool :=
  Nat.testBit 694 (c.toNat + 2 * (l.toNat + r.toNat + b.toNat + t.toNat))

def state : ℕ → ℕ → ℕ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n+1, x, y =>
    let s := state n
    rule (s x y) (s (inward x) y) (s (x+1) y) (s x (inward y)) (s x (y+1))

def a (n : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (n+1), (state n x 0).toNat * (10 : ℤ)^x

def numerator (n : ℕ) : ℤ :=
  ([1, 11, 100, 1090, 10000, 109000, 1001000, 10891000, 0, -10000000,
    10000000, -90000000, 0, 0, 0, 100000000] : List ℤ)[n]?.getD 0

open PowerSeries

theorem main :
    (PowerSeries.mk a * ((1 - X^2) * (1 - X^8 * 100000000)) = PowerSeries.mk numerator) ∧
    (∀ n : ℕ, 16 ≤ n → a n = a (n-2) + 100000000 * a (n-8) - 100000000 * a (n-10)) := by
  sorry

end OMA.S_oeis_a283644_c2
