-- corrects: mo-150291
import Mathlib
/-! # About large z behavior of the hypergeometric function ₂F₁(1/2,1/2;1;z)
Source: https://mathoverflow.net/questions/150291

On the real branch z < 1 we use Euler's integral for the Gauss function.
Test the proposed asymptotic equivalent along the positive real ray.

What was corrected (review issue #293409): the previous edition `mo-150291` compared
`₂F₁(1/2,1/2;1;(1-u/Λ²)/2)` with `-(Λ/π) √(2/u) log(u/Λ²)`, copying a sign slip from the
question's premise; Euler's integral is positive there while that expression is negative for
`u > Λ²`, so the previous edition was refuted by the sign alone. Here the asymptotic equivalent
has the positive sign `(Λ/π) √(2/u) log(u/Λ²)` (the standard
`₂F₁(1/2,1/2;1;z) ~ (1/π)(-z)^{-1/2} log(-z)` as `z → -∞`); `gaussHalf` and the limit are unchanged.

Credit: corrected statement: @TataSatyaPratheek.
-/
namespace OMA.S_mo_150291_c2
open Filter MeasureTheory
open scoped Topology
noncomputable def gaussHalf (z : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0:ℝ) 1, 1 / (Real.pi * Real.sqrt (t * (1-t) * (1-z*t)))

theorem main : ∀ Λ : ℝ, 0 < Λ → Tendsto
    (fun u : ℝ => gaussHalf ((1-u/Λ^2)/2) /
      (Λ / Real.pi * Real.sqrt (2/u) * Real.log (u/Λ^2))) atTop (𝓝 1) := by sorry
end OMA.S_mo_150291_c2
