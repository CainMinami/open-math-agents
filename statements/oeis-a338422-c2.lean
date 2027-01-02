-- corrects: oeis-a338422
import Mathlib

/-!
OEIS A338422: vertices of the figure made by n evenly spaced rays from each of four points on a circle,
https://oeis.org/A338422
Credit: @Harry-Jing

What the source asks. Four points are placed evenly spaced on a circle and n evenly spaced rays are drawn from each
of them; the first ray of each point goes opposite to the direction to the center, and a ray that hits another of the
four points is terminated there. a(n) is the number of vertices of the figure. The entry gives a table of quadratic
formulas for a(n), by residue classes of n, marked `Conjectured for 3 <= n <= 642` (L. Blomberg, 2020).

What this edition states. A partial answer: the conjectured formulas are correct for every n at least 3 that is not
a multiple of 8, without any upper bound on n. These are five of the nine rows of the table: n = 2 mod 4, n = 3 mod 4,
n = 1 mod 8, n = 4 mod 8 and n = 5 mod 8. The source proves nothing about its table, and no proof in the literature is
known to the author; the argument is the author's own.

What is NOT covered. The four remaining rows, those for multiples of 8 (n modulo 48 equal to 0; 8 or 40; 16 or 32;
24). There three or more rays can also meet at points off the two diagonals of the square (this already happens for
n = 16), and nothing is claimed here. The values for n = 1 and n = 2, which the entry lists apart from its table, are
not covered either.

What the earlier statement got wrong: it was the tautology `a n = a n` about a table of eight numbers, with no
geometry and no formula.

Conventions. The circle is the unit circle of the complex plane and the four points are 1, i, -1, -i (the count does
not change under similarities). Rays are numbered by j = 0, ..., n-1, and ray 0 points away from the center. The
source draws the figure inside a limiting circle about the center that is larger than the distance from the center to
every intersection (20 percent larger, see the comments of the companion entry https://oeis.org/A338421), and its
counts include the points where the rays reach that limit; for example a(3) = 24 is 4 points, 8 intersections and 12
ray ends. So the vertices are the four points, the points where two rays that do not lie on parallel lines meet, and the
points where a ray meets the limiting circle. Here the radius R of that circle is any number larger than the distance
from the center to every intersection; the first part of the theorem says that the intersections are finitely many, so
such R exist. Each formula is multiplied by its denominator 2 and read in the integers.
-/

namespace OMA.S_oeis_a338422_c2

/-- The four evenly spaced points `1, i, -1, -i` of the unit circle. -/
noncomputable def point (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)

/-- The unit direction of the `j`-th of the `n` evenly spaced rays from `point k`; the direction number `0` is
`point k` itself, that is, it points away from the center of the circle. -/
noncomputable def dir (n : ℕ) (k : Fin 4) (j : Fin n) : ℂ :=
  point k * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n)

/-- The `j`-th ray from `point k`, terminated at the first other one of the four points that it hits (if any): a
point of the full ray belongs to it when none of the four points lies strictly between the origin of the ray and it. -/
def ray (n : ℕ) (k : Fin 4) (j : Fin n) : Set ℂ :=
  {X | ∃ t : ℝ, 0 ≤ t ∧ X = point k + t * dir n k j ∧
    ∀ s : ℝ, 0 < s → s < t → ∀ k' : Fin 4, point k + s * dir n k j ≠ point k'}

/-- The four points, together with all points where two rays with non-parallel directions meet. -/
def nodes (n : ℕ) : Set ℂ :=
  {X | (∃ k : Fin 4, X = point k) ∨
    ∃ (k : Fin 4) (j : Fin n) (k' : Fin 4) (j' : Fin n), X ∈ ray n k j ∧ X ∈ ray n k' j' ∧
      (dir n k j * (starRingEnd ℂ) (dir n k' j')).im ≠ 0}

/-- The vertices of the figure drawn inside the circle of radius `R` about the center: the nodes, and the points
where a ray reaches that circle. -/
def vertices (n : ℕ) (R : ℝ) : Set ℂ :=
  nodes n ∪ {X | ‖X‖ = R ∧ ∃ (k : Fin 4) (j : Fin n), X ∈ ray n k j}

/-- The formulas of A338422 hold for every `n` at least `3` that is not a multiple of `8`. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ¬ 8 ∣ n →
    (nodes n).Finite ∧
    ∀ R : ℝ, (∀ X ∈ nodes n, ‖X‖ < R) →
      (n % 4 = 2 → 2 * ((vertices n R).ncard : ℤ) = 3 * (n : ℤ) ^ 2 - 6 * n + 18) ∧
      (n % 4 = 3 → 2 * ((vertices n R).ncard : ℤ) = 3 * (n : ℤ) ^ 2 + 6 * n + 3) ∧
      (n % 8 = 1 → 2 * ((vertices n R).ncard : ℤ) = 3 * (n : ℤ) ^ 2 + 6 * n + 7) ∧
      (n % 8 = 4 → 2 * ((vertices n R).ncard : ℤ) = 3 * (n : ℤ) ^ 2 - 10 * n + 34) ∧
      (n % 8 = 5 → 2 * ((vertices n R).ncard : ℤ) = 3 * (n : ℤ) ^ 2 + 6 * n + 23) := by sorry

end OMA.S_oeis_a338422_c2
