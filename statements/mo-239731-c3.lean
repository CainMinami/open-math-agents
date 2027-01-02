-- corrects: mo-239731-c2
import Mathlib

/-!
The average number of a class of reduced, primitive, positive definite binary quadratic forms,
https://mathoverflow.net/questions/239731

A binary quadratic form `f(x, y) = a x^2 + 2 b x y + c y^2` over `ℤ` is represented by the
triple `(a, b, c) : ℤ × ℤ × ℤ`. It is reduced if `0 < a < c` and `|2 b| ≤ a` (which
automatically implies positive definiteness and `N = a c - b^2 > 0`), and primitive if
`gcd(a, 2 b, c) = 1`. For each `N : ℕ`, `hstar N` denotes `h*_{-4N}`, the number of reduced,
primitive, positive definite forms with `a c - b^2 = N` and `gcd(b, c) = 1`.

How `mo-239731-c3` fixes `mo-239731-c2`:
The prior edition `mo-239731-c2` only established fixed-`N` preparatory facts (a finite
bounding box, the inequality `3 a^2 < 4 N`, and a Moebius inversion identity for `hstar N`)
and did not sum over `N ≤ x` or state an asymptotic as `x → ∞`. This edition directly states
the full asymptotic formula requested by the source:
  `(∑_{1 ≤ N ≤ x} h*_{-4N}) / x^(3/2) → 10 / (9 * π)` as `x → ∞`,
together with finiteness of each form set `FormSet N`.
-/

namespace OMA.S_mo_239731_c3

/-- Reduced condition for `a x^2 + 2 b x y + c y^2`: `0 < a < c` and `|2 b| ≤ a`. -/
def IsReduced (f : ℤ × ℤ × ℤ) : Prop :=
  0 < f.1 ∧ f.1 < f.2.2 ∧ |2 * f.2.1| ≤ f.1

/-- Primitive condition for `a x^2 + 2 b x y + c y^2`: `gcd(a, 2 b, c) = 1`. -/
def IsPrimitive (f : ℤ × ℤ × ℤ) : Prop :=
  Int.gcd (Int.gcd f.1 (2 * f.2.1) : ℤ) f.2.2 = 1

/-- The set of reduced, primitive, positive definite forms `a x^2 + 2 b x y + c y^2`
with `a c - b^2 = N` and `gcd(b, c) = 1`. -/
def FormSet (N : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {f | IsReduced f ∧ IsPrimitive f ∧ f.1 * f.2.2 - f.2.1 ^ 2 = (N : ℤ) ∧
       Int.gcd f.2.1 f.2.2 = 1}

/-- The count `h*_{-4N}` of reduced, primitive, positive definite forms of discriminant `-4N`
satisfying `gcd(b, c) = 1`. -/
noncomputable def hstar (N : ℕ) : ℕ :=
  (FormSet N).ncard

theorem main :
    (∀ N : ℕ, (FormSet N).Finite) ∧
    Filter.Tendsto
      (fun x : ℝ =>
        (∑ N ∈ Finset.Icc 1 ⌊x⌋₊, (hstar N : ℝ)) / x ^ ((3 : ℝ) / 2))
      Filter.atTop (nhds (10 / (9 * Real.pi))) := by sorry

end OMA.S_mo_239731_c3
