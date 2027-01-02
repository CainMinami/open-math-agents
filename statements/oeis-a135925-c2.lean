-- corrects: oeis-a135925
import Mathlib

/-!
# OEIS A135925

Source https://oeis.org/A135925, R. J. Mathar (Jan 23, 2020).

We interpret the printed recurrence without an initial exception, starting
at 4 since the sequence has offset 0 and the largest lag is 4.
This is stronger than an eventual recurrence. The question is whether
the specified square root branch yields a series satisfying this formula.
-/

namespace OMA.S_oeis_a135925_c2

open PowerSeries

noncomputable def gf (S : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  (X ^ 2 + X - 1) * (1 + 2 * X + S) *
    (1 - 5 * X + 2 * X ^ 2 + (3 * X - 1) * S) ^ 2 *
    (-1 + 3 * X + 2 * X ^ 2 + (1 - X) * S)

theorem main : ∃ S : ℚ⟦X⟧, S ^ 2 = 1 - 4 * X ∧ constantCoeff S = 1 ∧
    ∀ n : ℕ, 4 ≤ n →
      let a := fun k => coeff k (gf S)
      let t := (n : ℚ)
      4 * (t - 1) * (7678757997599 * t - 100709801435251) * a n +
      (-291262905844111 * t ^ 2 + 4745710679447853 * t - 12935393149282124) * a (n - 1) +
      3 * (268523622217993 * t ^ 2 - 4978734571371597 * t + 20251709258114720) * a (n - 2) +
      2 * (-196528865827703 * t ^ 2 + 4147266222561252 * t - 21888137659762186) * a (n - 3) -
      12 * (22463548140013 * t - 247087251730058) * (2 * t - 25) * a (n - 4) = 0 := by sorry

end OMA.S_oeis_a135925_c2
