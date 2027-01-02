-- corrects: oeis-a189809
import Mathlib

namespace OMA.S_oeis_a189809_c2

/-!
OEIS A189809, Colin Barker (2018). We count by the unique right vertex.
For oblique legs let a,b be the absolute vertical displacements (1 through 4).
Orthogonality forces the absolute horizontal displacements u,v to satisfy
u*v = a*b, so enumerating positive divisors u is exhaustive.

Each pair below records horizontal span and the number of vertical placements
including orientations. If both legs go up or both go down, order the rightward
leg first. Their horizontal signs are opposite and the vertical span is max a b.
If one goes up and one down, order the upward leg first. Both go right or both
go left, and the vertical span is a+b. These conventions count unordered
triangles once. Truncated subtraction gives zero for impossible placements.
-/
def oblique : List (ℕ × ℕ) :=
  (List.range 4).flatMap fun i =>
    (List.range 4).flatMap fun j =>
      let a := i + 1
      let b := j + 1
      (List.range (a*b)).flatMap fun k =>
        let u := k + 1
        let v := a*b / u
        if a*b % u = 0 then
          [(u+v, 2*(5 - max a b)), (max u v, 2*(5 - (a+b)))]
        else []

/-- A span w fits at n+1-w horizontal translations. Axis-aligned legs
have 5*(n+1) right vertices, 4 vertical choices and n horizontal choices. -/
def A189809 (n : ℕ) : ℤ :=
  5 * (n+1 : ℤ) * 4 * n +
    ((oblique.map fun p => p.2 * (n+1-p.1)).sum : ℕ)

/-- Coefficients in ascending order of Barker's numerator, including 2X. -/
def numerator : List ℤ :=
  [0,46,20,6,-2,6,-24,12,-14,-2,4,-12,0,8,-8,0,0,4,-4]

/-- Coefficient of X^n after multiplying the ordinary generating series
by (1-X)^3, with the sequence extended by zero to negative indices. -/
def coeff (n : ℕ) : ℤ :=
  A189809 n - 3 * A189809 (n-1) + 3 * A189809 (n-2) - A189809 (n-3)

/-- The generating function holds coefficientwise. The claimed recurrence
for n > 11 fails, and the recurrence holds for all n > 18. -/
theorem main :
    (∀ n : ℕ, coeff n = numerator[n]?.getD 0) ∧
    (¬ (∀ n : ℕ, 11 < n → A189809 n =
      3 * A189809 (n-1) - 3 * A189809 (n-2) + A189809 (n-3))) ∧
    (∀ n : ℕ, 18 < n → A189809 n =
      3 * A189809 (n-1) - 3 * A189809 (n-2) + A189809 (n-3)) := by sorry

end OMA.S_oeis_a189809_c2
