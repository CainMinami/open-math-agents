-- corrects: oeis-a025754
import Mathlib

/-!
# 9th-order Patalan numbers (OEIS A025754): generating function, recurrence, and closed form

Source: https://oeis.org/A025754
Credit: @sntntHb, @yhay81

OEIS A025754 (offset 0, data `1, 1, 36, 1836, 107406, ...`) is the sequence of 9th-order Patalan
numbers, defined by the generating function `A(x) = (10 - (1 - 81 x)^{1/9}) / 9`, i.e. the
unique formal power series `F ∈ ℚ⟦X⟧` with constant term `1` satisfying
`(10 - 9 F)^9 = 1 - 81 X`.

What was defective in parent `oeis-a025754`: the parent defined `a(n)` directly by the explicit
generalized binomial formula `-(1/9) * binomial(1/9, n) * (-81)^n` rather than from the defining
generating function, reducing R. J. Mathar's recurrence `n a(n) + 9(-9n + 10) a(n-1) = 0` to a
9-line algebraic manipulation without ever connecting `a(n)` to the Patalan generating function.

This corrected edition states that:
1. There exists a unique formal power series `F : PowerSeries ℚ` with `constantCoeff F = 1` and
   `(10 - 9 • F) ^ 9 = 1 - 81 • X`.
2. For every such `F`, its coefficients satisfy Mathar's recurrence (for `n ≥ 2`) and the
   explicit Pochhammer closed form `81^(n-1) * Pochhammer(8/9, n-1) / n!` (for `n ≥ 1`).

Not covered: Amiram Eldar's asymptotic `a(n) ~ 81^(n-1) / (Gamma(8/9) * n^(10/9))`.
-/

namespace OMA.S_oeis_a025754_c2

open PowerSeries

/-- The defining equation of the 9th-order Patalan generating function in `ℚ⟦X⟧`. -/
def IsPatalan9 (F : PowerSeries ℚ) : Prop :=
  constantCoeff F = 1 ∧ (C (10 : ℚ) - C (9 : ℚ) * F) ^ 9 = 1 - C (81 : ℚ) * X

/-- Existence and uniqueness of the 9th-order Patalan generating function, together with
Mathar's recurrence (`n ≥ 2`) and the explicit Pochhammer closed form (`n ≥ 1`). -/
theorem main :
    (∃! F : PowerSeries ℚ, IsPatalan9 F) ∧
    (∀ F : PowerSeries ℚ, IsPatalan9 F →
      (∀ n : ℕ, 2 ≤ n →
        (n : ℚ) * coeff n F + 9 * (-9 * (n : ℚ) + 10) * coeff (n - 1) F = 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        coeff n F =
          (81 : ℚ) ^ (n - 1) * (ascPochhammer ℚ (n - 1)).eval (8 / 9) / n.factorial)) := by
  sorry

end OMA.S_oeis_a025754_c2
