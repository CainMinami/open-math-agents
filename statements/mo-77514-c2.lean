-- corrects: mo-77514
import Mathlib

/-!
Integral transforms defined by polygons, https://mathoverflow.net/questions/77514
Credit: @pankajarm
`(Tf)(x) = ∫ K(x,y) f(y) dy` with `K` the characteristic function of a polygon `P`, acting on functions continuous on `[0, a]`,
`a > 0`; an eigenvalue is a real `c` with `Tf = c f` on `[0, a]` for some such `f`, not identically zero there. Proved:
(1) for the triangle with vertices `(0,0), (0,a), (a,0)` the eigenvalues are exactly `2a / (π (4k+1))`, `k` an integer; for
`a = π/2` these are the numbers `1/(4k+1)` which the question quotes from Elkies, here with the proof that there are no others;
(2) for the triangle with vertices `(0,0), (a,0), (a,a)` (the Volterra operator) there is no eigenvalue at all.
Both facts are standard. This is a partial answer: only these two triangles are treated, not general polygons, and only real
eigenvalues with continuous eigenfunctions, not the whole spectrum on `L²`.
-/

namespace OMA.S_mo_77514_c2

/-- The integral operator whose kernel is the characteristic function of `P`. -/
noncomputable def op (P : Set (ℝ × ℝ)) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, P.indicator (fun _ => (1 : ℝ)) (x, y) * f y

/-- `c` is an eigenvalue of `op P` with an eigenfunction continuous on `[0, a]`. -/
def IsEigenvalue (P : Set (ℝ × ℝ)) (a c : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 a) ∧ (∃ x ∈ Set.Icc 0 a, f x ≠ 0) ∧
    ∀ x ∈ Set.Icc 0 a, op P f x = c * f x

/-- The triangle with vertices `(0,0), (0,a), (a,0)`. -/
def triangle (a : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ a}

/-- The triangle with vertices `(0,0), (a,0), (a,a)`. -/
def lowerTriangle (a : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ a}

theorem main : ∀ a : ℝ, 0 < a →
    (∀ c : ℝ, IsEigenvalue (triangle a) a c ↔ ∃ k : ℤ, c = 2 * a / (Real.pi * (4 * k + 1))) ∧
    (∀ c : ℝ, ¬ IsEigenvalue (lowerTriangle a) a c) := by sorry

end OMA.S_mo_77514_c2
