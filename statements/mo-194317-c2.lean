-- corrects: mo-194317
import Mathlib

namespace OMA.S_mo_194317_c2

open Real MeasureTheory AddCircle

/-!
MathOverflow 194317 asks for examples in the literature. We give a mathematical
witness on the homogeneous round circle ℝ / 2πℤ. In its arclength coordinate
the positive Laplace operator is minus the second derivative of the periodic
lift. The two derivative conditions below express the classical eigenproblem.
Completeness is in L² for normalized Haar measure. Pairing opposite indices
counts each nonconstant basis vector once in the spectral Dirichlet series.
The completion uses Mathlib's convention at poles.
-/

abbrev RoundCircle := AddCircle (2 * π)

/-- Classical Laplace eigenfunction equation in the arclength covering chart. -/
def LaplaceEquation (u : C(RoundCircle, ℂ)) (μ : ℝ) : Prop :=
  ∃ v : ℝ → ℂ, ∀ x : ℝ,
    HasDerivAt (fun y : ℝ => u (y : RoundCircle)) (v x) x ∧
    HasDerivAt v (-(μ : ℂ) * u (x : RoundCircle)) x

theorem main :
    letI : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
    (∀ x y : RoundCircle, ∃ g : RoundCircle ≃ᵢ RoundCircle, g x = y) ∧
    ∃ (u : ℤ → C(RoundCircle, ℂ)) (μ : ℤ → ℝ)
      (B : HilbertBasis ℤ ℂ (Lp ℂ 2 (haarAddCircle (T := 2 * π))))
      (Z Λ : ℂ → ℂ),
      (∀ k, B k =ᵐ[haarAddCircle] u k) ∧
      (∀ k, LaplaceEquation (u k) (μ k)) ∧
      (∀ k, μ k = (k : ℝ) ^ 2) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        HasSum (fun n : ℕ =>
          1 / (μ (↑n + 1) : ℂ) ^ s + 1 / (μ (-(↑n + 1)) : ℂ) ^ s) (Z s)) ∧
      (∀ s : ℂ, Z s = 2 * riemannZeta (2 * s)) ∧
      (∀ s : ℂ, 1 / 2 < s.re → Λ s = (2 * s).Gammaℝ * Z s) ∧
      (∀ s : ℂ, Λ (1 / 2 - s) = Λ s) := by
  sorry

end OMA.S_mo_194317_c2
