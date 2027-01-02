-- corrects: oeis-a338421
import Mathlib

/-!
A338421: Place four points evenly spaced on a circle, draw n evenly spaced rays from each of the
points, a(n) is the number of regions thus created, https://oeis.org/A338421
Credit: @Harry-Jing

What the source asks. The entry (Lars Blomberg, 2020) defines a(n) as the number of plane regions cut
out by 4 n rays: n evenly spaced rays from each of four evenly spaced points of a circle, the first ray
of each point pointing away from the centre, a ray being terminated where it hits another of the points.
It conjectures, from computed values for n up to 642, a table of ten quadratic formulas for a(n), n at
least 3, selected by the residue of n modulo 4, 8 or 48.

What this edition states. A partial answer: the six rows of the conjectured table whose residue classes
consist of the n not divisible by 8 (n = 2 mod 4 and n = 1, 3, 4, 5, 7 mod 8), for every such n at
least 3, with no upper bound on n. The result and its proof are our own; the formulas are the ones
conjectured in the entry.

What is NOT covered. The four remaining rows, which are the n divisible by 8 (residues 0, 8, 16, 24, 32,
40 modulo 48), where many more triples of rays are concurrent, and the initial values a(1), a(2).

What the earlier statement got wrong. It defined a(n) to be the conjectured formula and proved that the
formula equals itself; the regions never appeared. Here `regions n` is the number of connected
components of the complement of the union of the rays in the plane.

Conventions. The plane is the complex plane, the circle is the unit circle, the four points are the
powers of i. The rays contain their starting point, and a terminated ray contains the point where it stops.
-/

namespace OMA.S_oeis_a338421_c2

/-- The four points, evenly spaced on the unit circle: 1, i, -1, -i. -/
noncomputable def pt (k : Fin 4) : ℂ := Complex.I ^ (k : ℕ)

/-- The unit direction of the `j`-th of the `n` evenly spaced rays from the point `pt k`; for `j = 0` it
is the direction opposite to the centre of the circle, that is `pt k` itself. -/
noncomputable def dir (n : ℕ) (k : Fin 4) (j : Fin n) : ℂ :=
  pt k * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / n)

/-- The `j`-th ray from `pt k`, as a set of points of the plane. It is terminated at the first of the
other points that it hits: a point at distance `t` from `pt k` belongs to the ray only when none of the
four points lies on it at a distance strictly between `0` and `t`. -/
def ray (n : ℕ) (k : Fin 4) (j : Fin n) : Set ℂ :=
  {z | ∃ t : ℝ, 0 ≤ t ∧ z = pt k + t * dir n k j ∧
    ∀ s : ℝ, 0 < s → s < t → ∀ l : Fin 4, pt k + s * dir n k j ≠ pt l}

/-- The number of regions: the number of connected components of the plane with all rays removed. -/
noncomputable def regions (n : ℕ) : ℕ :=
  Nat.card (ConnectedComponents ((⋃ (k : Fin 4) (j : Fin n), ray n k j)ᶜ : Set ℂ))

/-- The rows of the conjectured table of A338421 for the `n` not divisible by 8. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    (n % 4 = 2 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 - 4 * n + 4) / 2) ∧
    (n % 8 = 1 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n - 8) / 2) ∧
    (n % 8 = 3 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n - 6) / 2) ∧
    (n % 8 = 4 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 - 8 * n + 16) / 2) ∧
    (n % 8 = 5 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n + 4) / 2) ∧
    (n % 8 = 7 → (regions n : ℚ) = (3 * (n : ℚ) ^ 2 + 7 * n - 10) / 2) := by sorry

end OMA.S_oeis_a338421_c2
