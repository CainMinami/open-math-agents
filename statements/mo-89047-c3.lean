-- corrects: mo-89047-c2
import Mathlib

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ContDiff

namespace OMA.S_mo_89047_c3

/-!
MathOverflow 89047 (https://mathoverflow.net/questions/89047): bivariate
second-order Taylor approximation (delta method) for `E[g(X̄_n, Ȳ_n)]`, where
`g : ℝ × ℝ → ℝ` is smooth (not necessarily bounded) and `(X_i, Y_i)` is an
i.i.d. sequence of pairs of dependent random variables.

Previous editions were incomplete: `mo-89047` only checked the exact identity
for `g(x, y) = x * y`, and `mo-89047-c2` restricted to countable laws and only
disproved that finite moments alone suffice for `o(1 / n)` error, without
giving valid sufficient conditions or the true error order.

This statement gives the complete bivariate Oehlert-type answer on general
probability spaces:
1. Sufficient conditions and exact error order `O(1 / n^2)`: for any i.i.d.
   bivariate sequence `Z_i = (X_i, Y_i)` (without assuming `X_i` and `Y_i` are
   independent), any `C^4` (in particular smooth) function `g : ℝ × ℝ → ℝ` with
   polynomial growth `|g z| ≤ C * (1 + ‖z‖ ^ d)`, and finite `2q`-th moment
   `E[‖Z_0‖ ^ (2 * q)] < ∞` where `2 ≤ q` and `d ≤ 2 * q`, `g(X̄_n, Ȳ_n)` is
   integrable for every `n ≥ 1` and the second-order bivariate Taylor
   approximation around `m = (E[X_0], E[Y_0])` (including the mixed covariance
   term via `fderiv ℝ (fderiv ℝ g) m`) has error `O(1 / n^2)`.
2. Sharpness of `O(1 / n^2)`: there exist dependent `(X, Y)` with all finite
   moments and a smooth polynomially bounded `g` whose error is at least
   `c / n^2` for some `c > 0` and all `n ≥ 1`.
3. Necessity of a growth condition (extending the counterexample from
   `mo-89047-c2` to general probability spaces): without a growth bound on `g`,
   there exist dependent `(X, Y)` with all finite moments and a smooth `g` such
   that `g(X̄_n, Ȳ_n)` has all finite moments for every `n ≥ 1`, yet the
   second-order approximation error diverges to `+∞`.
-/

/-- The sample mean `(X̄_n, Ȳ_n)` of the first `n` observations of a bivariate
sequence `Z : ℕ → Ω → ℝ × ℝ`. -/
noncomputable def sampleMean {Ω : Type*} (Z : ℕ → Ω → ℝ × ℝ) (n : ℕ) (x : Ω) : ℝ × ℝ :=
  ((∑ i ∈ Finset.range n, (Z i x).1) / (n : ℝ),
   (∑ i ∈ Finset.range n, (Z i x).2) / (n : ℝ))

/-- The mean vector `(E[X], E[Y])` of a bivariate random variable `Z₀ : Ω → ℝ × ℝ`. -/
noncomputable def meanVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z₀ : Ω → ℝ × ℝ) : ℝ × ℝ :=
  (∫ x, (Z₀ x).1 ∂μ, ∫ x, (Z₀ x).2 ∂μ)

/-- The second-order multivariate Taylor approximation to `E[g(X̄_n, Ȳ_n)]`
around `m = (E[X], E[Y])`:
`g(m) + (1 / (2n)) E[D²g(m)(Z₀ - m, Z₀ - m)]`,
which contracts the full Hessian (including mixed partial derivatives) with the
covariance matrix of `(X, Y)`. -/
noncomputable def secondOrderApprox {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z₀ : Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  let m := meanVec μ Z₀
  g m + (∫ x, fderiv ℝ (fderiv ℝ g) m (Z₀ x - m) (Z₀ x - m) ∂μ) / (2 * (n : ℝ))

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : ℕ → Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ) (d q : ℕ) (C : ℝ),
      2 ≤ q → d ≤ 2 * q →
      iIndepFun Z μ →
      (∀ i, IdentDistrib (Z i) (Z 0) μ μ) →
      Integrable (fun x => ‖Z 0 x‖ ^ (2 * q)) μ →
      ContDiff ℝ 4 g →
      (∀ z : ℝ × ℝ, |g z| ≤ C * (1 + ‖z‖ ^ d)) →
      (∀ n : ℕ, 0 < n → Integrable (fun x => g (sampleMean Z n x)) μ) ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
        |(∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n| ≤
          K / (n : ℝ) ^ 2)) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : ℕ → Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
      iIndepFun Z μ ∧
      (∀ i, IdentDistrib (Z i) (Z 0) μ μ) ∧
      ¬ IndepFun (fun x => (Z 0 x).1) (fun x => (Z 0 x).2) μ ∧
      (∀ r : ℕ, Integrable (fun x => ‖Z 0 x‖ ^ r) μ) ∧
      ContDiff ℝ ∞ g ∧
      (∃ d : ℕ, ∃ C : ℝ, ∀ z : ℝ × ℝ, |g z| ≤ C * (1 + ‖z‖ ^ d)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
        c / (n : ℝ) ^ 2 ≤
          |(∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n|) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : ℕ → Ω → ℝ × ℝ) (g : ℝ × ℝ → ℝ),
      iIndepFun Z μ ∧
      (∀ i, IdentDistrib (Z i) (Z 0) μ μ) ∧
      ¬ IndepFun (fun x => (Z 0 x).1) (fun x => (Z 0 x).2) μ ∧
      (∀ r : ℕ, Integrable (fun x => ‖Z 0 x‖ ^ r) μ) ∧
      ContDiff ℝ ∞ g ∧
      (∀ n : ℕ, 0 < n → ∀ r : ℕ, 0 < r →
        Integrable (fun x => |g (sampleMean Z n x)| ^ r) μ) ∧
      Tendsto (fun n : ℕ =>
        |(∫ x, g (sampleMean Z n x) ∂μ) - secondOrderApprox μ (Z 0) g n|)
        atTop atTop) := by
  sorry

end OMA.S_mo_89047_c3
