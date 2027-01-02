-- corrects: mo-239731
import Mathlib

/-!
The average number of a class of reduced, primitive, positive definite binary quadratic forms,
https://mathoverflow.net/questions/239731
Credit: @pankajarm
Forms a x^2 + 2 b x y + c y^2 are triples (a, b, c) of integers. For N ≥ 1, R N is an explicit finite set, and we prove
it is exactly the set of reduced forms of the question with a c - b^2 = N (0 < a < c, |2b| ≤ a), and that these
satisfy 3 a^2 < 4 N. Main identity, the Moebius step suggested in Stopple's answer: the number h*(N) of primitive
reduced forms with gcd(b, c) = 1 equals the sum over divisors d of N of μ(d) times the number of primitive reduced
forms with d | b and d | c.
Background result: the asymptotic for the sum of h*(N) over N ≤ x, which is the question, is not covered.
-/

namespace OMA.S_mo_239731_c2

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Reduced positive definite forms of determinant `N`, inside an explicit box. -/
noncomputable def R (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc 1 (N : ℤ)) ×ˢ (Finset.Icc (-(N : ℤ)) N) ×ˢ (Finset.Icc 1 ((N : ℤ) + N ^ 2))).filter
    fun f => f.1 < f.2.2 ∧ |2 * f.2.1| ≤ f.1 ∧ f.1 * f.2.2 - f.2.1 ^ 2 = N

/-- Primitive: `gcd(a, 2b, c) = 1`. -/
abbrev Prim (f : ℤ × ℤ × ℤ) : Prop := Int.gcd (Int.gcd f.1 (2 * f.2.1) : ℤ) f.2.2 = 1

/-- The count `h*(N)` of the question. -/
noncomputable def hstar (N : ℕ) : ℕ := ((R N).filter fun f => Prim f ∧ Int.gcd f.2.1 f.2.2 = 1).card

theorem main : ∀ N : ℕ, 0 < N →
    (∀ a b c : ℤ, (a, b, c) ∈ R N ↔ 0 < a ∧ a < c ∧ |2 * b| ≤ a ∧ a * c - b ^ 2 = N) ∧
    (∀ f ∈ R N, 3 * f.1 ^ 2 < 4 * N) ∧
    (hstar N : ℤ) = ∑ d ∈ N.divisors,
      μ d * (((R N).filter fun f => Prim f ∧ (d : ℤ) ∣ f.2.1 ∧ (d : ℤ) ∣ f.2.2).card : ℤ) := by sorry

end OMA.S_mo_239731_c2
