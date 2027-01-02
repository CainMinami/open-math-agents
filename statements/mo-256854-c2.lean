-- corrects: mo-256854
import Mathlib

/-!
Find all rational points on the hyperelliptic curve y^2 = x^5 - 6x^3 + (2/9)x^2 - 3x, https://mathoverflow.net/questions/256854
Credit: @pankajarm
Proved: (1) a complete first descent, following Noam D. Elkies' comment that `x` can take only a few values modulo squares:
a rational `x ≠ 0` is the first coordinate of a rational point if and only if either `x = a^2 / (36 b^2)` with
`gcd(a, 6b) = 1` and `a^8 - 7776 a^4 b^4 + 10368 a^2 b^6 - 5038848 b^8` a square, or `x = -108 a^2 / b^2` with
`gcd(6a, b) = 1` and `b^8 + 8 a^2 b^6 + 23328 a^4 b^4 - 45349632 a^8` a square (`a, b` integers);
(2) the only rational point whose `x` is an integer is `(0, 0)`.
This is a partial answer: it reduces the question to these two degree-8 equations; which non-integral `x` occur, if any, is left open.
-/

namespace OMA.S_mo_256854_c2

/-- `(x, y)` is an affine rational point of the curve. -/
def OnCurve (x y : ℚ) : Prop := y ^ 2 = x ^ 5 - 6 * x ^ 3 + (2 / 9) * x ^ 2 - 3 * x

theorem main :
    (∀ x : ℚ, x ≠ 0 →
      ((∃ y : ℚ, OnCurve x y) ↔
        (∃ a b w : ℤ, b ≠ 0 ∧ Int.gcd a (6 * b) = 1 ∧ x = (a : ℚ) ^ 2 / (36 * (b : ℚ) ^ 2) ∧
          w ^ 2 = a ^ 8 - 7776 * a ^ 4 * b ^ 4 + 10368 * a ^ 2 * b ^ 6 - 5038848 * b ^ 8) ∨
        (∃ a b w : ℤ, b ≠ 0 ∧ Int.gcd (6 * a) b = 1 ∧ x = -108 * (a : ℚ) ^ 2 / (b : ℚ) ^ 2 ∧
          w ^ 2 = b ^ 8 + 8 * a ^ 2 * b ^ 6 + 23328 * a ^ 4 * b ^ 4 - 45349632 * a ^ 8))) ∧
    (∀ (x : ℤ) (y : ℚ), OnCurve x y ↔ x = 0 ∧ y = 0) := by sorry

end OMA.S_mo_256854_c2
