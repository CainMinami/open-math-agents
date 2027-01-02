-- corrects: mo-80329
import Mathlib

/-!
The completion at the non-rational singularity of `z³ = y(y² - x²)(x - 1)`, https://mathoverflow.net/questions/80329
Credit: @pankajarm
Partial answer, about the completed local ring at the origin, which is modelled by its usual presentation `K[[x,y,z]]/(f)` with
`f = z³ - y(y² - x²)(x - 1)`, over any field `K` with `3 ≠ 0`. It is isomorphic, by an isomorphism fixing `x` and `y`, to
`K[[x,y,z]]/(g)` with `g = z³ - y(y² - x²)`. If also `2 ≠ 0`, the plane cubic `g = 0` has no singular point with coordinates in `K`,
so the singularity is formally the cone over that cubic. No ideal `(y - cx, z)` with `c` in `K` is principal in
`K[[x,y,z]]/(f)`; `c = 0, 1, -1` give the three ideals `(y,z)`, `(y-x,z)`, `(y+x,z)` of the question. That this presentation is the
completion is not proved here, and `Pic(T)` and the class group of the local ring at the origin are left open.
-/

namespace OMA.S_mo_80329_c2

open MvPowerSeries

/-- The power series ring `K[[x,y,z]]`, with `x = X 0`, `y = X 1`, `z = X 2`. -/
abbrev R (K : Type) [Field K] := MvPowerSeries (Fin 3) K

/-- The equation of the surface. -/
noncomputable def f (K : Type) [Field K] : R K := X 2 ^ 3 - X 1 * (X 1 ^ 2 - X 0 ^ 2) * (X 0 - 1)

/-- The equation of the cone. -/
noncomputable def g (K : Type) [Field K] : R K := X 2 ^ 3 - X 1 * (X 1 ^ 2 - X 0 ^ 2)

theorem main : ∀ (K : Type) [Field K], (3 : K) ≠ 0 →
    (∃ e : (R K ⧸ Ideal.span {f K}) ≃ₐ[K] (R K ⧸ Ideal.span {g K}),
      e (Ideal.Quotient.mk _ (X 0)) = Ideal.Quotient.mk _ (X 0) ∧
      e (Ideal.Quotient.mk _ (X 1)) = Ideal.Quotient.mk _ (X 1)) ∧
    ((2 : K) ≠ 0 → ∀ p : Fin 3 → K,
      (∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i
        (MvPolynomial.X 2 ^ 3 - MvPolynomial.X 1 * (MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 ^ 2))) = 0) →
      p = 0) ∧
    (∀ c : K,
      ¬ (Ideal.span {Ideal.Quotient.mk (Ideal.span {f K}) (X 1 - C c * X 0),
          Ideal.Quotient.mk (Ideal.span {f K}) (X 2)}).IsPrincipal) := by sorry

end OMA.S_mo_80329_c2
