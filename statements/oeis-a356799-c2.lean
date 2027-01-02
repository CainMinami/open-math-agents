-- corrects: oeis-a356799
import Mathlib

/-!
# Regions in a regular 2n-gon cut by chords between opposite sides (OEIS A356799)

Source: OEIS A356799, "T(n,k) (n >= 2, k >= 1) is the number of regions formed in a regular 2n-gon
by straight line segments when connecting the k+1 points that divide each side into k equal parts to
the equivalent point on the side diagonally opposite." Formula section, for n >= 3: "Conjectured
formula for the rows for odd values of k", "for the rows for even values of k" (n mod 3 = 1 or 2,
and (n - 3) mod 6 = 0), "for the columns for odd values of k", and "for T(n,2)".

**What was wrong.** The earlier statement compared a table of the first 30 listed values with
itself. It said that the entry has no conjecture.

**What changed.** `T n k` is now the number of regions of the polygon, and `main` contains all the
conjectured formulas.

Notes.
* Equivalent points on opposite sides lie on one perpendicular to these sides, so the chords between
  two opposite sides are parallel. For n = 2 this gives the k by k grid and T(2,k) = k^2, as in the
  entry. Joining points opposite through the centre would give another picture.
* The sides are traversed in one direction, so the point t/k of side j is joined to the point
  (k-t)/k of side j + n.
* The regions are the connected components of the open polygon without the chords.
* The formula for the columns with odd k is the formula for the rows with odd k, written otherwise.
  It is not repeated.
* For n divisible by 6 and even k > 2 the entry gives no formula, and none is stated. The case n = 6
  has been settled since (Zenodo, doi 10.5281/zenodo.24795989).
* Checked by computer with this picture: the first 45 listed values, the formulas for 3 ≤ n ≤ 13 and
  k ≤ 7 with nk ≤ 50, and those with k = 1, 2 for n ≤ 25.
-/

namespace OMA.S_oeis_a356799_c2

/-- Vertex number `j` of the regular `2n`-gon, for `j` modulo `2n`. -/
noncomputable def vertex (n j : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I * j / n)

/-- The point that divides side number `j` in the ratio `t : k - t`. -/
noncomputable def sidePoint (n k j t : ℕ) : ℂ :=
  vertex n j + ((t : ℝ) / (k : ℝ) : ℝ) * (vertex n (j + 1) - vertex n j)

/-- The union of the chords between equivalent points of opposite sides. -/
def chords (n k : ℕ) : Set ℂ :=
  {z | ∃ j t : ℕ, t ≤ k ∧ z ∈ segment ℝ (sidePoint n k j t) (sidePoint n k (j + n) (k - t))}

/-- The open regular `2n`-gon. -/
def polygon (n : ℕ) : Set ℂ := interior (convexHull ℝ (Set.range (vertex n)))

/-- A356799: the number of regions of the polygon made by the chords. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.card (ConnectedComponents ↥(polygon n \ chords n k))

/-- The formulas conjectured in OEIS A356799. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n →
      (∀ k : ℕ, 1 ≤ k → Odd k →
        2 * (T n k : ℤ) =
          ((n : ℤ) ^ 2 - n) * k ^ 2 + 2 * (n : ℤ) ^ 2 * k + ((n : ℤ) ^ 2 - 3 * n + 2)) ∧
      (∀ k : ℕ, 1 ≤ k → Even k → n % 3 ≠ 0 →
        2 * (T n k : ℤ) = ((n : ℤ) ^ 2 - n) * k ^ 2 + 2 * (((n / 2 : ℕ) : ℤ) + 1) * n * k) ∧
      (∀ k : ℕ, 1 ≤ k → Even k → n % 6 = 3 →
        4 * (T n k : ℤ) =
          (2 * (n : ℤ) ^ 2 - 3 * n) * k ^ 2 + 2 * ((n : ℤ) ^ 2 + 2 * n) * k) ∧
      T n 2 = 2 * (3 * n / 2) * n := by
  sorry

end OMA.S_oeis_a356799_c2
