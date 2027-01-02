-- corrects: mo-259202
import Mathlib

/-!
The group of automorphisms of a polynomial ring in two variables over an integral domain,
https://mathoverflow.net/questions/259202
Credit: @pankajarm

Background result: the Nagata automorphism, the element of `Aut_D D[x,y]` cited in the question's
edit (van den Essen, Prop. 5.1.9). For every commutative ring `D` and `a ∈ D`, with
`Δ = a x + y²`, the map `x ↦ x - 2yΔ - aΔ²`, `y ↦ y + aΔ` is a `D`-algebra automorphism of
`D[x,y]` (`MvPolynomial (Fin 2) D`, `x = X 0`, `y = X 1`), it fixes `Δ`, its inverse is
`x ↦ x + 2yΔ - aΔ²`, `y ↦ y - aΔ`, and for `a ≠ 0` it is neither affine nor triangular.
Not covered: that it is not tame when `a` is a nonunit, and the amalgamated-product question.
-/

namespace OMA.S_mo_259202_c2

open MvPolynomial

/-- `φ` sends `x` and `y` to polynomials of degree at most `1`. -/
def IsAffine {D : Type} [CommRing D]
    (φ : MvPolynomial (Fin 2) D ≃ₐ[D] MvPolynomial (Fin 2) D) : Prop :=
  ∃ a b c d e f : D,
    φ (X 0) = C a * X 0 + C b * X 1 + C c ∧
    φ (X 1) = C d * X 0 + C e * X 1 + C f

/-- `φ` is de Jonquières: `x ↦ a x + c`, `y ↦ b y + p(x)`. -/
def IsTriangular {D : Type} [CommRing D]
    (φ : MvPolynomial (Fin 2) D ≃ₐ[D] MvPolynomial (Fin 2) D) : Prop :=
  ∃ (a b c : D) (p : Polynomial D),
    φ (X 0) = C a * X 0 + C c ∧
    φ (X 1) = C b * X 1 + Polynomial.aeval (X 0) p

/-- `Δ = a x + y²`. -/
noncomputable def Δ {D : Type} [CommRing D] (a : D) : MvPolynomial (Fin 2) D :=
  C a * X 0 + X 1 ^ 2

theorem main : ∀ (D : Type) [CommRing D] (a : D),
    ∃ φ : MvPolynomial (Fin 2) D ≃ₐ[D] MvPolynomial (Fin 2) D,
      φ (X 0) = X 0 - 2 * X 1 * Δ a - C a * Δ a ^ 2 ∧
      φ (X 1) = X 1 + C a * Δ a ∧
      φ (Δ a) = Δ a ∧
      φ.symm (X 0) = X 0 + 2 * X 1 * Δ a - C a * Δ a ^ 2 ∧
      φ.symm (X 1) = X 1 - C a * Δ a ∧
      (a ≠ 0 → ¬ IsAffine φ ∧ ¬ IsTriangular φ) := by
  sorry

end OMA.S_mo_259202_c2
