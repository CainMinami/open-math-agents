-- corrects: mo-383032
import Mathlib

/-!
Which n-gons of diameter 1 maximize the moment of inertia?, https://mathoverflow.net/questions/383032
Credit: @pankajarm

This is a partial answer: it settles the case `n = 4`. Every convex quadrilateral of diameter at
most `1` has polar moment of inertia about its centroid (uniform density `1`) at most
`(5 - √3)/72`, and this value is attained, so the square (`1/24`) is not optimal.
A convex quadrilateral is modelled by its diagonals: after a rigid motion its diagonals meet at the
origin, with vertices `(a,0), (cz,cs), (-b,0), (-dz,-ds)`, `a,b,c,d ≥ 0`, `z²+s² = 1`, `s ≥ 0`
(this reduction is not formalized). The moment is defined for any polygon by the Green's
theorem (shoelace) formulas. Not covered: uniqueness of the maximizer, and `n ≥ 5`.
The bound and its proof are from Cameron-Lyons' review comment on the Left to Solve site.
-/

namespace OMA.S_mo_383032_c2

/-- Cross product of the consecutive vertices `v i`, `v (i+1 mod n)` of a polygon. -/
def cross (v : ℕ → ℝ × ℝ) (n i : ℕ) : ℝ :=
  (v i).1 * (v ((i + 1) % n)).2 - (v ((i + 1) % n)).1 * (v i).2

/-- Area of the polygon with counterclockwise vertices `v 0, …, v (n-1)` (shoelace). -/
noncomputable def area (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, cross v n i) / 2

/-- `∫ x` over the polygon. -/
noncomputable def momentX (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, cross v n i * ((v i).1 + (v ((i + 1) % n)).1)) / 6

/-- `∫ y` over the polygon. -/
noncomputable def momentY (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, cross v n i * ((v i).2 + (v ((i + 1) % n)).2)) / 6

/-- `∫ (x² + y²)` over the polygon (moment about the origin). -/
noncomputable def secondMoment (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, cross v n i *
    ((v i).1 ^ 2 + (v i).1 * (v ((i + 1) % n)).1 + (v ((i + 1) % n)).1 ^ 2 +
     (v i).2 ^ 2 + (v i).2 * (v ((i + 1) % n)).2 + (v ((i + 1) % n)).2 ^ 2)) / 12

/-- Polar moment of inertia about the centroid: `∫ |p|² - area · |centroid|²`. -/
noncomputable def inertia (v : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  secondMoment v n - (momentX v n ^ 2 + momentY v n ^ 2) / area v n

/-- All pairwise distances between the vertices are at most `1`. -/
def diamLe (v : ℕ → ℝ × ℝ) (n : ℕ) : Prop :=
  ∀ i j, i < n → j < n → ((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2 ≤ 1

/-- The quadrilateral with diagonals along `(1,0)` and `(z,s)`, meeting at the origin. -/
def quad (a b c d z s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, 0)
  | 1 => (c * z, c * s)
  | 2 => (-b, 0)
  | _ => (-(d * z), -(d * s))

theorem main :
    (∀ a b c d z s : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ s → z ^ 2 + s ^ 2 = 1 →
        diamLe (quad a b c d z s) 4 → inertia (quad a b c d z s) 4 ≤ (5 - √3) / 72) ∧
      (diamLe (quad (√3 / 2) (1 - √3 / 2) (1 / 2) (1 / 2) 0 1) 4 ∧
        inertia (quad (√3 / 2) (1 - √3 / 2) (1 / 2) (1 / 2) 0 1) 4 = (5 - √3) / 72) ∧
      (diamLe (quad (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 1) 4 ∧
        inertia (quad (1 / 2) (1 / 2) (1 / 2) (1 / 2) 0 1) 4 = 1 / 24 ∧
        (1 : ℝ) / 24 < (5 - √3) / 72) := by
  sorry

end OMA.S_mo_383032_c2
