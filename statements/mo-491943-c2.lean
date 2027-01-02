-- corrects: mo-491943
import Mathlib

/-!
Degree of bisector curve of two plane algebraic curves, https://mathoverflow.net/questions/491943
Credit: @pankajarm
This is a partial answer: `main` computes the bisector equation, over the real plane, in the two cases discussed in the
question; the generic degree for higher d, e is not covered. (1) Two circles with distinct centres a, b and radii
r, s > 0: the bisector (all normal feet allowed) is the zero set of the product of the two conics with foci a, b and
parameters r - s and r + s, a polynomial of total degree exactly 4. This explains the degree 4 found in the question where
four hyperbolas were expected: each conic already contains both signs, since its points are exactly those whose focal
distances have sum or absolute difference |m|. (2) Two non-parallel lines (d = e = 1): the bisector is the zero set of an
explicit polynomial of total degree exactly 2. So 2de(d+e-2) and 2de(d+e+1) are not the degrees in these cases.
The degree is that of the displayed equation, multiplicities included (for r = s one conic is a double line).
-/

namespace OMA.S_mo_491943_c2
open MvPolynomial

abbrev PlanePoly := MvPolynomial (Fin 2) ℝ
abbrev Point := Fin 2 → ℝ

/-- squared Euclidean distance -/
noncomputable def sqDist (p q : Point) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2

/-- `q` lies on the curve `f = 0` and the segment `pq` is normal to the curve at `q` (the question's equations). -/
def IsNormalFoot (f : PlanePoly) (p q : Point) : Prop :=
  eval q f = 0 ∧ -(eval q (pderiv 1 f)) * (p 0 - q 0) + eval q (pderiv 0 f) * (p 1 - q 1) = 0

/-- The zero set of `h` is the bisector of the curves `f = 0` and `g = 0`. -/
def DefinesBisector (f g h : PlanePoly) : Prop :=
  ∀ p : Point, eval p h = 0 ↔
    ∃ q r : Point, IsNormalFoot f p q ∧ IsNormalFoot g p r ∧ sqDist p q = sqDist p r

/-- squared distance to `a`, as a polynomial -/
noncomputable def distPoly (a : Point) : PlanePoly := (X 0 - C (a 0)) ^ 2 + (X 1 - C (a 1)) ^ 2

/-- the circle with centre `a` and radius `r` -/
noncomputable def circle (a : Point) (r : ℝ) : PlanePoly := distPoly a - C (r ^ 2)

/-- the conic with foci `a`, `b` and parameter `m` -/
noncomputable def conic (a b : Point) (m : ℝ) : PlanePoly :=
  (C (m ^ 2) + distPoly a - distPoly b) ^ 2 - C (4 * m ^ 2) * distPoly a

/-- the line `n₀ x + n₁ y + c = 0` -/
noncomputable def line (n : Point) (c : ℝ) : PlanePoly := C (n 0) * X 0 + C (n 1) * X 1 + C c

theorem main :
    (∀ (a b : Point) (r s : ℝ), a ≠ b → 0 < r → 0 < s →
      DefinesBisector (circle a r) (circle b s) (conic a b (r - s) * conic a b (r + s)) ∧
      (conic a b (r - s) * conic a b (r + s)).totalDegree = 4) ∧
    (∀ (a b : Point) (m : ℝ) (p : Point), eval p (conic a b m) = 0 ↔
      √(sqDist p a) + √(sqDist p b) = |m| ∨ |√(sqDist p a) - √(sqDist p b)| = |m|) ∧
    (∀ (n n' : Point) (c c' : ℝ), n 0 * n' 1 - n 1 * n' 0 ≠ 0 →
      let h : PlanePoly := C (n' 0 ^ 2 + n' 1 ^ 2) * line n c ^ 2 - C (n 0 ^ 2 + n 1 ^ 2) * line n' c' ^ 2
      DefinesBisector (line n c) (line n' c') h ∧ h.totalDegree = 2) := by sorry

end OMA.S_mo_491943_c2
