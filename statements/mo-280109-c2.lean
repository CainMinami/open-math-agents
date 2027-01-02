-- corrects: mo-280109
import Mathlib

/-!
Obstruction to lifting coherent sheaves on discrete valuation ring, https://mathoverflow.net/questions/280109
Credit: @pankajarm
Partial answer, for the affine model xy = t suggested in a comment by Piotr Achinger: a coherent sheaf that lifts over R̄
need not lift over R. Sheaves on {xy = t} over A are finitely generated modules over A[x, y]/(xy - t), and E is the
skyscraper sheaf at the node (0, 0) of the special fibre. `main` proves: over a discrete valuation ring A with nonzero t
in the maximal ideal, E has an A-flat lift if and only if t is not irreducible; and if t is a uniformizer of R, then E has
a flat lift over the integral closure R̄ of R in an algebraic closure of Frac R, for every maximal ideal of R̄.
Projective families and the version for locally free sheaves are left open.
-/

namespace OMA.S_mo_280109_c2

open MvPolynomial

/-- The coordinate ring `A[x, y]/(xy - t)`. -/
abbrev B (A : Type) [CommRing A] (t : A) : Type :=
  MvPolynomial (Fin 2) A ⧸ Ideal.span {(X 0 * X 1 - C t : MvPolynomial (Fin 2) A)}

/-- The coordinate functions: `coord A t 0` is `x` and `coord A t 1` is `y`. -/
noncomputable def coord (A : Type) [CommRing A] (t : A) (i : Fin 2) : B A t := Ideal.Quotient.mk _ (X i)

/-- `M` is a flat lift of the skyscraper sheaf at the node: it is finitely generated over `A[x, y]/(xy - t)`, flat over
`A`, and `M / 𝔪 M` is `A / 𝔪` with `x` and `y` acting as zero. -/
def IsNodeLift (A : Type) [CommRing A] (t : A) (𝔪 : Ideal A) (M : Type) [AddCommGroup M] [Module A M]
    [Module (B A t) M] : Prop :=
  Module.Finite (B A t) M ∧ Module.Flat A M ∧
    ∃ p : M →ₗ[A] A ⧸ 𝔪, Function.Surjective p ∧ LinearMap.ker p = 𝔪 • (⊤ : Submodule A M) ∧
      ∀ i m, p (coord A t i • m) = 0

/-- The skyscraper sheaf at the node has a flat lift over `A`. -/
def NodeLifts (A : Type) [CommRing A] (t : A) (𝔪 : Ideal A) : Prop :=
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module A M) (_ : Module (B A t) M) (_ : IsScalarTower A (B A t) M),
    IsNodeLift A t 𝔪 M

theorem main :
    (∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (t : A), t ≠ 0 →
      t ∈ IsLocalRing.maximalIdeal A →
        (NodeLifts A t (IsLocalRing.maximalIdeal A) ↔ ¬ Irreducible t)) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (t : R), Irreducible t →
      ¬ NodeLifts R t (IsLocalRing.maximalIdeal R) ∧
      ∀ 𝔫 : Ideal (integralClosure R (AlgebraicClosure (FractionRing R))), 𝔫.IsMaximal →
        NodeLifts (integralClosure R (AlgebraicClosure (FractionRing R))) (algebraMap R _ t) 𝔫) := by sorry

end OMA.S_mo_280109_c2
