-- corrects: mo-224329
import Mathlib

/-!
Unit in cyclotomic field, https://mathoverflow.net/questions/224329
Credit: @Harry-Jing

The question: for which `n` is `1 + 2 (ζ + ζ⁻¹)`, with `ζ` a primitive `n`-th root of unity, a
unit in the ring of integers of `ℚ(ζ)`? Peter Mueller conjectures in a comment that this holds
exactly for `n = 3, 4, 7, 10, 24`; that classification is open and is NOT stated here.

This edition is a PARTIAL ANSWER (kind B): it states, for every `n ≥ 1`, the reduction proved in
the only answer of the thread (building on Ilya Bogdanov's comment that the question is about the
norm). Let `t` be the integer sequence with `t 0 = 0`, `t 1 = 5`, `t 2 = 15`,
`t (k + 3) = t (k + 2) - 2 t (k + 1) + 8 t k` (so `t k = 2 ^ k |a ^ k - 1| ^ 2` with `a` a root of
`2 x ^ 2 + x + 2`), and `N n = ∏_{d ∣ n} t d ^ μ (n / d)`. Then the absolute value of the norm of
`1 + 2 (ζ + ζ⁻¹)` from `ℚ(ζ)` to `ℚ` equals `N n`, and so the element is a unit exactly when
`N n = 1`. The answer itself says it only reduces the question to another problem (primitive
prime divisors of the ternary recurrence `t`); whether `N n = 1` only for `n = 3, 4, 7, 10, 24`
is not covered, nor is the computer search up to `n = 300000` mentioned in a comment.

The earlier statement only checked that the element is a unit for the five listed values of
`n`, a finite check that says nothing about which `n` work in general.

Conventions: `ℚ(ζ)` is Mathlib's `CyclotomicField n ℚ`, `ζ` is any primitive `n`-th root of
unity in its ring of integers, and `ζ⁻¹` is written `ζ ^ (n - 1)` (equal to it since `ζ ^ n = 1`,
and it keeps the element inside the ring of integers). `μ` is the Möbius function, with integer
exponents in `ℚ`.
-/

namespace OMA.S_mo_224329_c2

/-- The ternary recurrence of the answer: `t 0 = 0`, `t 1 = 5`, `t 2 = 15` and
`t (k + 3) = t (k + 2) - 2 t (k + 1) + 8 t k`. -/
def t : ℕ → ℤ
  | 0 => 0
  | 1 => 5
  | 2 => 15
  | (k + 3) => t (k + 2) - 2 * t (k + 1) + 8 * t k

/-- The quantity `N n = ∏_{d ∣ n} t d ^ μ (n / d)` of the answer, a rational number. -/
def N (n : ℕ) : ℚ :=
  ∏ d ∈ n.divisors, (t d : ℚ) ^ (ArithmeticFunction.moebius (n / d))

theorem main : ∀ (n : ℕ) [NeZero n] (ζ : NumberField.RingOfIntegers (CyclotomicField n ℚ)),
    IsPrimitiveRoot ζ n →
    |Algebra.norm ℚ ((1 + 2 * (ζ + ζ ^ (n - 1)) : NumberField.RingOfIntegers
        (CyclotomicField n ℚ)) : CyclotomicField n ℚ)| = N n ∧
      (IsUnit (1 + 2 * (ζ + ζ ^ (n - 1))) ↔ N n = 1) := by sorry

end OMA.S_mo_224329_c2
