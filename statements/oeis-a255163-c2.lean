-- corrects: oeis-a255163
import Mathlib

/-!
OEIS A255163, Colin Barker's two conjectures.
The two drawings https://oeis.org/A255163/a255163_1.pdf and
https://oeis.org/A255163/a255163_2.pdf motivate the following metric model.
At each level the regular hexagon has side (also circumradius) s.
The next circle is its incircle. The right triangle from the hexagon
centre to a side midpoint and endpoint gives the first equation.
The current circle spans from the common baseline to the top vertex
of the concentric congruent point-up hexagon, so its diameter is
the apothem plus the circumradius. This specifies the interpretation
of the drawings, which the entry does not describe in words.
-/

namespace OMA.S_oeis_a255163_c2

def Nested (s R : ℕ → ℝ) : Prop :=
  s 0 = 4 ∧ ∀ n, 0 < s n ∧ 0 < R n ∧
    R (n + 1) ^ 2 + (s n / 2) ^ 2 = s n ^ 2 ∧
    2 * R n = R (n + 1) + s n

def IrrationalPart (R : ℕ → ℝ) (a : ℕ → ℤ) : Prop :=
  ∀ n, ∃ b : ℤ, R n = (b : ℝ) + (a n : ℝ) * Real.sqrt 3

theorem main : (∃ s R, Nested s R) ∧
    ∀ s R, Nested s R → ∃ a, IrrationalPart R a ∧
      (∀ c, IrrationalPart R c → c = a) ∧
      (∀ n : ℕ, a (n + 2) = -12 * a (n + 1) + 12 * a n) ∧
      PowerSeries.mk (fun n => (a n : ℚ)) *
        (12 * PowerSeries.X ^ 2 - 12 * PowerSeries.X - 1) =
          -(14 * PowerSeries.X + 1) := by
  sorry

end OMA.S_oeis_a255163_c2
