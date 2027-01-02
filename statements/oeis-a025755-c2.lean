-- corrects: oeis-a025755
import Mathlib

/-!
# 10th-order Patalan numbers (OEIS A025755): generating function, recurrence, and closed form

Source: https://oeis.org/A025755
Credit: @Heart-galaxy, @yhay81

OEIS A025755 (offset 0, data `1, 1, 45, 2850, 206625, ...`) is the sequence of 10th-order Patalan
numbers, defined by the generating function `A(x) = (11 - (1 - 100 x)^{1/10}) / 10`, i.e. the
unique formal power series `F ∈ ℚ⟦X⟧` with constant term `1` satisfying
`(11 - 10 F)^10 = 1 - 100 X`.

What was defective in parent `oeis-a025755`: the parent defined `a(n)` directly by Robert Israel's
explicit Pochhammer formula `100^(n-1) * Pochhammer(9/10, n-1) / n!` rather than from the
defining generating function, reducing R. J. Mathar's recurrence `n a(n) + 10(-10n + 11) a(n-1) = 0`
to a 6-line `field_simp; ring` identity without ever connecting `a(n)` to the Patalan generating
function.

This corrected edition states that:
1. There exists a unique formal power series `F : PowerSeries ℚ` with `constantCoeff F = 1` and
   `(11 - 10 • F) ^ 10 = 1 - 100 • X`.
2. For every such `F`, its coefficients satisfy Mathar's recurrence (for `n ≥ 2`) and Robert
   Israel's Pochhammer closed form (for `n ≥ 1`).

Not covered: Amiram Eldar's asymptotic `a(n) ~ 100^(n-1) / (Gamma(9/10) * n^(11/10))`.
-/

namespace OMA.S_oeis_a025755_c2

open PowerSeries

/-- The defining equation of the 10th-order Patalan generating function in `ℚ⟦X⟧`. -/
def IsPatalan10 (F : PowerSeries ℚ) : Prop :=
  constantCoeff F = 1 ∧ (C (11 : ℚ) - C (10 : ℚ) * F) ^ 10 = 1 - C (100 : ℚ) * X

/-- Existence and uniqueness of the 10th-order Patalan generating function, together with
Mathar's recurrence (`n ≥ 2`) and Israel's Pochhammer closed form (`n ≥ 1`). -/
theorem main :
    (∃! F : PowerSeries ℚ, IsPatalan10 F) ∧
    (∀ F : PowerSeries ℚ, IsPatalan10 F →
      (∀ n : ℕ, 2 ≤ n →
        (n : ℚ) * coeff n F + 10 * (-10 * (n : ℚ) + 11) * coeff (n - 1) F = 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        coeff n F =
          (100 : ℚ) ^ (n - 1) * (ascPochhammer ℚ (n - 1)).eval (9 / 10) / n.factorial)) := by
  sorry

end OMA.S_oeis_a025755_c2
