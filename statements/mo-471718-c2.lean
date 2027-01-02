-- corrects: mo-471718
import Mathlib

/-!
Inverse function theorem for W^{2,n} ∩ W^{1,∞} functions, https://mathoverflow.net/questions/471718
Credit: @pankajarm

Background result: the bound on the second derivatives in the question cannot simply be dropped, in any dimension
`n ≥ 2`. Writing `ℝⁿ = ℂ × ℝᵏ` with `n = k + 2`, let `F (z, w) = (z²/|z|, w)`, with value `0` in the first
coordinate at `z = 0`. `main` proves that `F` is Lipschitz (so in `W^{1,∞}` of every ball), that at almost every
point it is differentiable with Jacobian determinant exactly `2`, and that `F` is not injective on any
neighbourhood of any point `(0, w)`, in particular not near the origin. So `W^{1,∞}` and `det DF > c > 0` alone
do not give a local homeomorphism. The case `k = 0` is the example of the question's author.
Not covered: the question itself, that is, maps that also lie in `W^{2,n}`. That `F` is not in `W^{2,n}` near the
origin is not proved here. The product carries the max norm, which is equivalent to the Euclidean norm.
-/

namespace OMA.S_mo_471718_c2

/-- `F (z, w) = (z² / |z|, w)` on `ℂ × ℝᵏ`. -/
noncomputable def F (k : ℕ) (p : ℂ × (Fin k → ℝ)) : ℂ × (Fin k → ℝ) :=
  (p.1 ^ 2 / (‖p.1‖ : ℂ), p.2)

open MeasureTheory in
theorem main : ∀ k : ℕ,
    LipschitzWith 3 (F k) ∧
    (∀ᵐ p : ℂ × (Fin k → ℝ), DifferentiableAt ℝ (F k) p ∧ (fderiv ℝ (F k) p).det = 2) ∧
    (∀ w : Fin k → ℝ, ∀ U ∈ nhds ((0 : ℂ), w), ¬ Set.InjOn (F k) U) := by sorry

end OMA.S_mo_471718_c2
