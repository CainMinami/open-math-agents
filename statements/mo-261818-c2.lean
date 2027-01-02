-- corrects: mo-261818
import Mathlib

/-!
Has anybody studied continued fractions in function spaces?, https://mathoverflow.net/questions/261818
Credit: @pankajarm

The question asks how the iterates of `F(x) = 1 + 1/x` behave when `x` is a function `ℝ → ℝ` and the
operations are pointwise. With `Φ = (1+√5)/2` and `ψ = (1-√5)/2`, `main` describes the behaviour:
(1) `Fⁿ(x)` converges pointwise to the constant function `Φ` exactly when `x` never takes the value `ψ`;
(2) where `x t = ψ`, every iterate has the value `ψ` at `t`, so the pointwise limit always exists;
(3) the convergence to `Φ` is uniform on `ℝ` exactly when `|x - ψ|` is bounded below by some `δ > 0`;
(4) for continuous `x` avoiding `ψ` the convergence is locally uniform.
Convention: `1/0 = 0` as in Mathlib, so a value `0` is sent to `1`; at points whose orbit never meets `0`
this is the usual iteration. The literature part of the question is not answered here.
-/

namespace OMA.S_mo_261818_c2

/-- `x ↦ 1 + 1/x` on functions, with pointwise operations. -/
noncomputable def F (x : ℝ → ℝ) : ℝ → ℝ := fun t => 1 + 1 / x t

open Filter Topology in
theorem main : ∀ x : ℝ → ℝ,
    (Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 (fun _ => Real.goldenRatio)) ↔
      ∀ t, x t ≠ Real.goldenConj) ∧
    (∀ t, x t = Real.goldenConj → ∀ n : ℕ, F^[n] x t = Real.goldenConj) ∧
    (TendstoUniformly (fun n : ℕ => F^[n] x) (fun _ => Real.goldenRatio) atTop ↔
      ∃ δ > 0, ∀ t, δ ≤ |x t - Real.goldenConj|) ∧
    (Continuous x → (∀ t, x t ≠ Real.goldenConj) →
      TendstoLocallyUniformly (fun n : ℕ => F^[n] x) (fun _ => Real.goldenRatio) atTop) := by sorry

end OMA.S_mo_261818_c2
