-- corrects: mo-345230
import Mathlib

namespace OMA.S_mo_345230_c2

open MvPolynomial
noncomputable section

/-!
Variation of Gauss/Jacobi sums on a variety (MathOverflow 345230).

Present V in projective n-space by homogeneous equations of positive degree.
On the standard open Xᵢ ≠ 0 the equations are dehomogenized by setting Xᵢ = 1.
Smoothness is imposed over the base field on each such affine chart.
-/
structure Presentation (K : Type) [Field K] (n : ℕ) where
  equations : Set (MvPolynomial (Fin (n+1)) K)
  graded : ∀ f ∈ equations, ∃ d : ℕ, f.IsHomogeneous (d+1)
  smooth : ∀ i : Fin (n+1), Algebra.Smooth K
    (MvPolynomial (Fin (n+1)) K ⧸ Ideal.span (insert (X i - 1) equations))

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- Rational points on the full affine cone, including the origin. -/
def cone (V : Presentation K n) : Finset (Fin (n+1) → K) := by
  classical
  exact Finset.univ.filter fun x => ∀ f ∈ V.equations, eval x f = 0

/-- Cone point count for a hyperplane section. Frequency zero gives the full cone. -/
def sectionCount (V : Presentation K n) (y : Fin (n+1) → K) : ℕ := by
  classical
  exact ((cone V).filter fun x => ∑ i, y i * x i = 0).card

/-- Complex realization of the character, with a specified value at zero. -/
def value (χ : MulChar K ℂ) (e : ℂ) (x : K) : ℂ := by
  classical
  exact if x = 0 then e else χ x

/--
An exact hyperplane section formula for the cone Jacobi sum. Both usual
conventions at zero for trivial characters are allowed. The additive character
is auxiliary. The geometric data on the right are ordinary unweighted counts,
independent of all the characters. The equation X₀ + X₁ + X₂ = 0 gives
the line in the question. In fact the identity persists for singular V.
-/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K] (n : ℕ) (V : Presentation K n)
      (χ : Fin (n+1) → MulChar K ℂ) (e : Fin (n+1) → ℂ)
      (_he : ∀ i, χ i ≠ 1 → e i = 0)
      (ψ : AddChar K ℂ), ψ.IsPrimitive →
      let q : ℂ := Fintype.card K
      (q - 1) * q ^ (n+1) * (∑ x ∈ cone V, ∏ i, value (χ i) (e i) (x i)) =
        ∑ y : Fin (n+1) → K, (q * sectionCount V y - (cone V).card) *
          ∏ i, (gaussSum (χ i) (ψ.mulShift (-y i)) + e i) := by sorry

end
end OMA.S_mo_345230_c2
