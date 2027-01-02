-- corrects: mo-434486
import Mathlib

/-!
# Characterizations of convex functions with Lipschitz gradient and `C²` Hessian bounds

Source: https://mathoverflow.net/questions/434486
MathOverflow 434486 (score 9, 0 answers, 4 comments) recalls the classical six-way
equivalence characterizing convex `C¹` functions `f : ℝⁿ → ℝ` with `L`-Lipschitz gradient
(and the characterization among all convex functions without assuming `C¹`, via the
second-difference bound `f(x + h) + f(x - h) - 2 f(x) ≤ L ‖h‖²`), and asks for analogous
characterizations of `C²` convex functions (with a comment asking about Hessian-type
conditions for `C²` functions).

The parent statement `mo-434486` (flagged on 2026-12-13) stated only the one-dimensional
second-derivative test (`f'' ≥ 0` implies convex on `ℝ`).

This corrected edition preserves the parent statement verbatim and states:
1. **Parent 1D test verbatim**: every twice-differentiable `f : ℝ → ℝ` with
   `0 ≤ deriv^[2] f x` everywhere is convex on `Set.univ`.
2. **Full six-way equivalence for `C¹` convex functions with `L`-Lipschitz gradient**
   on every real Hilbert space `E` and every `L > 0` (the first theorem stated in MO 434486):
   `L`-Lipschitz gradient, convexity of `(L / 2) ‖x‖² - f x`, the quadratic upper bound,
   upper monotonicity `⟪∇f x - ∇f y, x - y⟫ ≤ L ‖x - y‖²`, the co-coercive descent lower
   bound `f x + ⟪∇f x, y - x⟫ + (1 / (2 L)) ‖∇f x - ∇f y‖² ≤ f y`, and Baillon-Haddad
   co-coercivity `(1 / L) ‖∇f x - ∇f y‖² ≤ ⟪∇f x - ∇f y, x - y⟫`.
3. **Second-difference characterization without assuming `C¹`** on every finite-dimensional
   real inner product space `E` and every `L > 0` (the second theorem stated in MO 434486):
   a convex function `f : E → ℝ` satisfies `f(x + h) + f(x - h) - 2 f(x) ≤ L ‖h‖²` for all
   `x, h` if and only if `f` is `C¹` with `L`-Lipschitz gradient.
4. **Multidimensional `C²` convexity characterization**: on every real Hilbert space `E`,
   a `C²` function `f : E → ℝ` is convex on `Set.univ` if and only if its second Fréchet
   derivative is positive semidefinite everywhere (`∀ x v, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v`).
5. **`C²` Hessian characterization of `L`-smooth convexity**: on every real Hilbert space
   `E` and every `L > 0`, a `C²` function `f : E → ℝ` is convex with `L`-Lipschitz gradient
   if and only if `0 ≤ fderiv ℝ (fderiv ℝ f) x v v ≤ L ‖v‖²` for all `x, v`.

Not covered: non-`C²` regularity conditions guaranteeing that a convex function is `C²`
(such as Lusin-type characterizations of `C²` convex functions).

Credit: @yhay81
-/

open scoped RealInnerProductSpace

namespace OMA.S_mo_434486_c2

theorem main :
    (∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
      (∀ x, 0 ≤ deriv^[2] f x) → ConvexOn ℝ Set.univ f) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → ℝ) (L : ℝ), 0 < L → ContDiff ℝ 1 f → ConvexOn ℝ Set.univ f →
      let c1 := ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖
      let c2 := ConvexOn ℝ Set.univ (fun x : E => L / 2 * ‖x‖ ^ 2 - f x)
      let c3 := ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2
      let c4 := ∀ x y : E, ⟪gradient f x - gradient f y, x - y⟫ ≤ L * ‖x - y‖ ^ 2
      let c5 := ∀ x y : E,
        f x + ⟪gradient f x, y - x⟫ + 1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 ≤ f y
      let c6 := ∀ x y : E,
        1 / L * ‖gradient f x - gradient f y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫
      (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧ (c4 ↔ c5) ∧ (c5 ↔ c6)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [FiniteDimensional ℝ E] (f : E → ℝ) (L : ℝ), 0 < L → ConvexOn ℝ Set.univ f →
      ((∀ x h : E, f (x + h) + f (x - h) - 2 * f x ≤ L * ‖h‖ ^ 2) ↔
        (ContDiff ℝ 1 f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖))) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → ℝ), ContDiff ℝ 2 f →
      (ConvexOn ℝ Set.univ f ↔ ∀ x v : E, 0 ≤ fderiv ℝ (fderiv ℝ f) x v v)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (f : E → ℝ) (L : ℝ), 0 < L → ContDiff ℝ 2 f →
      ((ConvexOn ℝ Set.univ f ∧ ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) ↔
        (∀ x v : E,
          0 ≤ fderiv ℝ (fderiv ℝ f) x v v ∧ fderiv ℝ (fderiv ℝ f) x v v ≤ L * ‖v‖ ^ 2))) := by
  sorry

end OMA.S_mo_434486_c2
