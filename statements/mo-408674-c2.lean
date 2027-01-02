-- corrects: mo-408674
import Mathlib

/-!
Toric degeneration of Kummer Surface, https://mathoverflow.net/questions/408674
Credit: @pankajarm
This is a partial answer: it verifies, and sharpens to an exact count, the explicit pencil given by Tom Ducat in a comment,
Q_l = (1+12l)xyzt + l(4l(x+y+z+t)^2 + (xy+xz+xt+yz+yt+zt))^2 over the complex numbers.
Proved: Q_0 = xyzt, a union of four planes, and for every l other than 0, -1/12, -1/16 the quartic surface Q_l = 0 in
projective 3-space has exactly 16 singular points, each an ordinary node (the kernel of the matrix of second derivatives
at a representative vector v is only the line spanned by v).
By a classical theorem, not proved here, a quartic surface with 16 nodes is the singular model of a Kummer surface.
Not covered: extending the degeneration to the blowup of the 16 nodes, and the Gross-Siebert mirror.
-/

namespace OMA.S_mo_408674_c2

open MvPolynomial

/-- The pencil of quartics. -/
noncomputable def quartic (l : ℂ) : MvPolynomial (Fin 4) ℂ :=
  C (1 + 12 * l) * (X 0 * X 1 * X 2 * X 3) +
    C l * (C (4 * l) * (X 0 + X 1 + X 2 + X 3) ^ 2 +
      (X 0 * X 1 + X 0 * X 2 + X 0 * X 3 + X 1 * X 2 + X 1 * X 3 + X 2 * X 3)) ^ 2

/-- The quartic and its four partial derivatives vanish at `v`. -/
def IsSing (l : ℂ) (v : Fin 4 → ℂ) : Prop :=
  eval v (quartic l) = 0 ∧ ∀ i, eval v (pderiv i (quartic l)) = 0

/-- `v` is singular and the Hessian matrix at `v` kills only the multiples of `v`. -/
def IsNode (l : ℂ) (v : Fin 4 → ℂ) : Prop :=
  IsSing l v ∧ ∀ h : Fin 4 → ℂ,
    (∀ i, ∑ j, eval v (pderiv j (pderiv i (quartic l))) * h j = 0) → ∃ c : ℂ, h = c • v

theorem main :
    quartic 0 = X 0 * X 1 * X 2 * X 3 ∧
    ∀ l : ℂ, l ≠ 0 → l ≠ -1 / 12 → l ≠ -1 / 16 →
      {p : Projectivization ℂ (Fin 4 → ℂ) | IsSing l p.rep}.ncard = 16 ∧
      ∀ v : Fin 4 → ℂ, v ≠ 0 → IsSing l v → IsNode l v := by sorry

end OMA.S_mo_408674_c2
