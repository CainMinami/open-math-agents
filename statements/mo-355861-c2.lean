-- corrects: mo-355861
import Mathlib

/-!
What is the most general formulation of Gauss's circle problem?, https://mathoverflow.net/questions/355861
Credit: @pankajarm
Background result: the factor `1/4` in the question's `N(X) = πX/4 + …`. Points `(x, y) ∈ ℤ²` stand for
`x + iy ∈ ℤ[i]`, with norm `x² + y²`. `main` proves, for every `X : ℕ`, that the lattice points of norm `≤ X` number
exactly `1 + 4·#Q(X)`, where `Q(X)` is the quadrant `x > 0, y ≥ 0` (one generator per nonzero ideal; the link to ideals
of `ℤ[i]` is not formalized): rotation `(x, y) ↦ (-y, x)` (multiplication by `i`) permutes the four quadrants.
The error-term exponents, the number-field generalisation and the question itself are not covered.
-/

namespace OMA.S_mo_355861_c2

/-- Lattice points `(x, y)` with `x² + y² ≤ X` (they lie in the box `[-X, X]²`). -/
noncomputable def pts (X : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(X : ℤ)) X ×ˢ Finset.Icc (-(X : ℤ)) X).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ X)

/-- The quadrant `x > 0, y ≥ 0` of `pts X`. -/
noncomputable def quad (X : ℕ) : Finset (ℤ × ℤ) := (pts X).filter (fun p => 0 < p.1 ∧ 0 ≤ p.2)

theorem main : ∀ X : ℕ, (pts X).card = 1 + 4 * (quad X).card := by sorry

end OMA.S_mo_355861_c2
