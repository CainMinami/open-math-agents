-- corrects: mo-429053
import Mathlib

/-!
Stable sets for gradient flow of functions with singularities, https://mathoverflow.net/questions/429053
Credit: @pankajarm
Two structure results on `W^s(p)`, for the flow `u' = ∇f(u)` (the convention in which a Morse critical point has stable
set of dimension the Morse index). Part 1: for differentiable `f` on `ℝᵐ` and any `p`, every point of `W^s(p)` other than
`p` lies in `{f < f(p)}`. Part 2: for every real-analytic `f : ℝ → ℝ` and every critical point `p`, however degenerate,
there is `r > 0` such that on `I = (p - r, p + r)` the stable set is exactly `{p} ∪ {f < f(p)}`; it is one of `{p}`,
`[p, p + r)`, `(p - r, p]`, `I`; and its Hausdorff dimension is `0` if `p` is a local minimum of `f` and `1` otherwise.
Part 3 (examples with zero Hessian at `0`): for `-x⁴/4`, `x⁴/4`, `x³/3` the full stable sets of `0` are `ℝ`, `{0}`,
`(-∞, 0]`.
The earlier edition of this problem computes the stable sets of one explicit quartic family on `ℝ × ℝᵏ`, which already
shows that the Hessian does not determine the dimension; the new content here is the classification for all analytic `f`
of one variable and the general inclusion of Part 1. This is a partial answer: a structure theorem in dimension at
least two (stratification, dimension) is not covered.
-/

open Filter Topology Set Gradient

namespace OMA.S_mo_429053_c2

/-- `W^s(p)`: starting points of a forward trajectory of `u' = ∇f(u)` that tends to `p`. -/
def stableSet {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (p : E) : Set E :=
  {z | ∃ u : ℝ → E, u 0 = z ∧ (∀ t, 0 ≤ t → HasDerivAt u (∇ f (u t)) t) ∧ Tendsto u atTop (𝓝 p)}

open Classical in
theorem main :
    (∀ (m : ℕ) (f : EuclideanSpace ℝ (Fin m) → ℝ), Differentiable ℝ f → ∀ p,
      stableSet f p ⊆ {p} ∪ {x | f x < f p}) ∧
    (∀ f : ℝ → ℝ, (∀ x, AnalyticAt ℝ f x) → ∀ p, deriv f p = 0 →
      ∃ r > 0,
        stableSet f p ∩ Ioo (p - r) (p + r) = ({p} ∪ {x | f x < f p}) ∩ Ioo (p - r) (p + r) ∧
        (stableSet f p ∩ Ioo (p - r) (p + r) = {p} ∨
          stableSet f p ∩ Ioo (p - r) (p + r) = Ico p (p + r) ∨
          stableSet f p ∩ Ioo (p - r) (p + r) = Ioc (p - r) p ∨
          stableSet f p ∩ Ioo (p - r) (p + r) = Ioo (p - r) (p + r)) ∧
        dimH (stableSet f p ∩ Ioo (p - r) (p + r)) = if IsLocalMin f p then 0 else 1) ∧
    ((deriv (deriv fun x : ℝ => -x ^ 4 / 4) 0 = 0 ∧ stableSet (fun x : ℝ => -x ^ 4 / 4) 0 = univ) ∧
      (deriv (deriv fun x : ℝ => x ^ 4 / 4) 0 = 0 ∧ stableSet (fun x : ℝ => x ^ 4 / 4) 0 = {0}) ∧
      (deriv (deriv fun x : ℝ => x ^ 3 / 3) 0 = 0 ∧ stableSet (fun x : ℝ => x ^ 3 / 3) 0 = Iic 0)) := by sorry

end OMA.S_mo_429053_c2
