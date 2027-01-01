-- corrects: oeis-a145647
import Mathlib

/-! https://oeis.org/A145647 and https://oeis.org/A145646
Barker's three conjectures, tested for compatibility with the rounded quadratic
model of A145646. The unknown scale is 10^10 divided by the Rydberg constant.
Either nearest integer is allowed at ties. Only published values are used as data.
Even compatibility of a single formula with some such calibration is at issue. -/

namespace OMA.S_oeis_a145647_c2

def gap (w : ℕ → ℤ) (n : ℕ) : ℤ := w (n + 1) - w n

noncomputable def series (w : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (gap w n : ℚ)

def recurrence (w : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 4 < n → gap w n =
    2 * gap w (n-1) - 2 * gap w (n-2) + 2 * gap w (n-3) - gap w (n-4)

theorem main :
    ∃ (c : ℝ) (w : ℕ → ℤ), 0 < c ∧
    (∀ n : ℕ, 1 ≤ n → |(w n : ℝ) - c * (n : ℝ)^2| ≤ 1/2) ∧
    w 1 = 911 ∧ w 2 = 3645 ∧ w 3 = 8201 ∧ w 4 = 14580 ∧ w 5 = 22782 ∧
    w 6 = 32806 ∧ w 7 = 44652 ∧ w 8 = 58321 ∧ w 9 = 73813 ∧
    w 10 = 91127 ∧ w 11 = 110263 ∧ w 12 = 131222 ∧ w 13 = 154004 ∧
    gap w 13 = 24604 ∧
    ((let x : PowerSeries ℚ := PowerSeries.X
      series w * ((1 - x)^2 * (1 + x^2)) =
        x * (2734 - 912*x + 2735*x^2 - 912*x^3)) ∨
     (∀ n : ℕ, 1 ≤ n → (gap w n : ℂ) =
       (3646 + (-Complex.I)^n + Complex.I^n + 7290 * (n : ℂ)) / 4) ∨
     recurrence w) := by sorry

end OMA.S_oeis_a145647_c2
