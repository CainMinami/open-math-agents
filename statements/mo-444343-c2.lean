-- corrects: mo-444343
import Mathlib

/-!
How to calculate the genus of a 3 dimensional curve (f(kx,ky,kz)) using the Newton polyhedra?
https://mathoverflow.net/questions/444343
Credit: @pankajarm

This is a partial answer, about the polynomial `f` written out in the question: counting interior
lattice points does not give the genus there. For `m ≠ 0`, `main` proves that the Newton polygon of
the slice `f(x,y,0)` has exactly 10 interior lattice points, and yet the affine curve `f(x,y,0) = 0`
is the image of the punctured line `s ≠ 0` under an explicit Laurent parametrization with a
polynomial inverse. So that curve is isomorphic to `ℂ` minus a point and its genus is 0, not 10 (the
coefficients are degenerate for the polygon). The word "genus" itself is used only in this comment.
For every `m`, `main` also shows that `f(x,y,z) = 0` is a surface, not a curve: its part with
`x + iy ≠ 0` is parametrized bijectively by the two free parameters `s ≠ 0` and `z`.
The general genus formula for curves cut out by two equations in 3-space (Khovanskii) is not covered.
The count 10 and the factorization `f = (x + iy)^2 + i (x^2 + y^2 + z^2 - m + iz)^3` behind the
parametrization are taken from the earlier edition of this problem.
-/

namespace OMA.S_mo_444343_c2

open Complex

/-- The polynomial of the question, copied term by term. -/
def f (m x y z : ℂ) : ℂ :=
  x^2 - y^2 - 3*x^4*z - 6*x^2*y^2*z - 3*y^4*z + z^3 - 6*x^2*z^3 - 6*y^2*z^3 - 3*z^5
    + 6*x^2*z*m + 6*y^2*z*m + 6*z^3*m - 3*z*m^2
    + I*(x^6 + 2*x*y + 3*x^4*y^2 + 3*x^2*y^4 + y^6 - 3*x^2*z^2 + 3*x^4*z^2 - 3*y^2*z^2
      + 6*x^2*y^2*z^2 + 3*y^4*z^2 - 3*z^4 + 3*x^2*z^4 + 3*y^2*z^4 + z^6 - 3*x^4*m
      - 6*x^2*y^2*m - 3*y^4*m + 3*z^2*m - 6*x^2*z^2*m - 6*y^2*z^2*m - 3*z^4*m
      + 3*x^2*m^2 + 3*y^2*m^2 + 3*z^2*m^2 - m^3)

/-- Coefficient of `x^i y^j` in the slice `f(x,y,0)`. -/
def coef (m : ℂ) : ℕ → ℕ → ℂ
  | 6, 0 => I
  | 4, 2 => 3*I
  | 2, 4 => 3*I
  | 0, 6 => I
  | 1, 1 => 2*I
  | 4, 0 => -3*m*I
  | 2, 2 => -6*m*I
  | 0, 4 => -3*m*I
  | 2, 0 => 1 + 3*m^2*I
  | 0, 2 => -1 + 3*m^2*I
  | 0, 0 => -m^3*I
  | _, _ => 0

/-- The Newton polygon of the slice `f(x,y,0)`. -/
def newtonPolygon (m : ℂ) : Set (ℝ × ℝ) :=
  convexHull ℝ {p | ∃ i j : ℕ, coef m i j ≠ 0 ∧ p = ((i : ℝ), (j : ℝ))}

/-- The parametrization: `x + iy = i s^3` and `x - iy = (i s^2 - z^2 + m - i z)/(i s^3)`. -/
noncomputable def par (m s z : ℂ) : ℂ × ℂ :=
  let u := I*s^3
  let w := (I*s^2 - z^2 + m - I*z) / (I*s^3)
  ((u + w)/2, (u - w)/(2*I))

/-- A polynomial in `x, y`, inverse to `s ↦ par m s 0` on the slice. -/
noncomputable def inv (m : ℂ) (p : ℂ × ℂ) : ℂ :=
  -(p.1^2 + p.2^2 - m)^2 * ((p.1 + I*p.2) + I*(p.1 - I*p.2)*((p.1^2 + p.2^2)^2
    - 3*(p.1^2 + p.2^2)*m + 3*m^2)) / m^3

theorem main :
    (∀ m : ℂ, m ≠ 0 →
      (∀ x y : ℂ, f m x y 0 =
        ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, coef m i j * x^i * y^j) ∧
      {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ interior (newtonPolygon m)}.ncard = 10 ∧
      Set.BijOn (fun s => par m s 0) {s | s ≠ 0} {p | f m p.1 p.2 0 = 0} ∧
      Set.InvOn (inv m) (fun s => par m s 0) {s | s ≠ 0} {p | f m p.1 p.2 0 = 0}) ∧
    (∀ m : ℂ, Set.BijOn (fun q : ℂ × ℂ => ((par m q.1 q.2).1, (par m q.1 q.2).2, q.2))
      {q | q.1 ≠ 0} {p | f m p.1 p.2.1 p.2.2 = 0 ∧ p.1 + I*p.2.1 ≠ 0}) := by sorry

end OMA.S_mo_444343_c2
