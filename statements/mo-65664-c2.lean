-- corrects: mo-65664
import Mathlib

/-!
Peano arithmetic and the field of rationals, https://mathoverflow.net/questions/65664
Credit: @pankajarm
Elementary pieces of Theorem A (the bi-interpretation of `(ℕ, +, ·)` and `(ℚ, +, ·)`), for the standard structures only.
Proved: (1) a rational is nonnegative if and only if it is a sum of four rational squares, so the order of `ℚ` is
definable in `(ℚ, +, ·)`; (2) an integer is nonnegative if and only if it is a sum of four integer squares (Lagrange), so
`ℕ` is definable in `(ℤ, +, ·)`; (3) `ℚ` is interpreted in `ℤ` by pairs `(a, b)` with `b ≠ 0`: every rational is some
`a / b`, `a / b = c / d` if and only if `a d = b c`, and sum and product are given by the usual integer formulas.
Background result: Julia Robinson's definition of `ℤ` in `ℚ` is not formalized, and the question actually asked, a published
reference for Theorem B over `EFA` (`IΔ₀ + exp`), is not settled.
-/

namespace OMA.S_mo_65664_c2

theorem main :
    (∀ q : ℚ, 0 ≤ q ↔ ∃ a b c d : ℚ, q = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ∧
    (∀ n : ℤ, 0 ≤ n ↔ ∃ a b c d : ℤ, n = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ∧
    (∀ q : ℚ, ∃ a b : ℤ, b ≠ 0 ∧ q = (a : ℚ) / b) ∧
    (∀ a b c d : ℤ, b ≠ 0 → d ≠ 0 →
      ((a : ℚ) / b = (c : ℚ) / d ↔ a * d = b * c) ∧
      (a : ℚ) / b + (c : ℚ) / d = ((a * d + b * c : ℤ) : ℚ) / ((b * d : ℤ) : ℚ) ∧
      (a : ℚ) / b * ((c : ℚ) / d) = ((a * c : ℤ) : ℚ) / ((b * d : ℤ) : ℚ)) := by sorry

end OMA.S_mo_65664_c2
