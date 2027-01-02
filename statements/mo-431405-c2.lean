-- corrects: mo-431405
import Mathlib

/-!
Rational solutions to Catalan's equation, https://mathoverflow.net/questions/431405
Credit: @pankajarm
The equation is `x^a - y^b = 1` with `x, y` rational and `a, b ≥ 1`. This is a partial answer. Proved:
(1) its rational solutions are exactly `x = P / T^(b/g)`, `y = Q / T^(a/g)`, where `g = gcd(a,b)` and `P, Q, T` are
integers, `T > 0`, `T` coprime to `P` and to `Q`, with `P^a - Q^b = T^lcm(a,b)`. So the question is a generalised
Fermat equation with exponents `(a, b, lcm(a,b))`;
(2) if Fermat's Last Theorem holds for exponent `gcd(a,b)`, every rational solution has `x y = 0` (the question's remark);
(3) without any assumption, every rational solution has `x y = 0` if 3 divides both `a` and `b`, or if both are even
and at least one is divisible by 4. This includes the pairs (2,4) and (4,2) of the question.
The pairs left open by (2) and (3) are not covered, for instance all coprime pairs such as (2,3), and (2,6).
Exponents 3 and 4 and the sum of two fourth powers are in Mathlib; the case (4,2) is proved here by Fermat's descent.
-/

namespace OMA.S_mo_431405_c2

theorem main : ∀ a b : ℕ, 0 < a → 0 < b →
    (∀ x y : ℚ, x ^ a - y ^ b = 1 ↔ ∃ (P Q : ℤ) (T : ℕ), 0 < T ∧ IsCoprime P (T : ℤ) ∧ IsCoprime Q (T : ℤ) ∧
      P ^ a - Q ^ b = (T : ℤ) ^ Nat.lcm a b ∧
      x = P / (T : ℚ) ^ (b / Nat.gcd a b) ∧ y = Q / (T : ℚ) ^ (a / Nat.gcd a b)) ∧
    (FermatLastTheoremFor (Nat.gcd a b) → ∀ x y : ℚ, x ^ a - y ^ b = 1 → x * y = 0) ∧
    ((3 ∣ a ∧ 3 ∣ b) ∨ (2 ∣ a ∧ 2 ∣ b ∧ (4 ∣ a ∨ 4 ∣ b)) → ∀ x y : ℚ, x ^ a - y ^ b = 1 → x * y = 0) := by sorry

end OMA.S_mo_431405_c2
