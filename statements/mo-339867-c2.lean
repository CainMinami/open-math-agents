-- corrects: mo-339867
import Mathlib

namespace OMA.S_mo_339867_c2

open MeasureTheory

/--
MathOverflow 339867 (`https://mathoverflow.net/questions/339867`) concerns jump-clock
mean-square error estimates in probability/stochastic processes. The parent statement
`mo-339867` restricted to a finite sample space `[Fintype Ω]` with finite weighted sums.
This corrected edition generalizes to an arbitrary measure space `(Ω, μ)` (including
infinite probability spaces) and any finite index set `s : Finset J` of `L²(μ)`-orthogonal
clock errors `e : J → Ω → ℝ`, stating:
1. Exact `L²(μ)` Pythagorean identity: if `∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => e i w * e j w) μ`
   and `∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ w, e i w * e j w ∂μ = 0`, then
   `∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ = ∑ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ`.
2. Mean-square clock error bound: if additionally
   `∀ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ ≤ C * ∫ w, (Δ i w) ^ 4 ∂μ`, then
   `∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ ≤ C * ∑ i ∈ s, ∫ w, (Δ i w) ^ 4 ∂μ`.

Not covered: Skorokhod embedding existence and continuous-time martingale constructions.
Credit: @Kay0k1, @yhay81
-/
theorem main :
    ∀ {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
      (s : Finset J) (e Δ : J → Ω → ℝ) (C : ℝ),
      (∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => e i w * e j w) μ) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ w, e i w * e j w ∂μ = 0) →
      (∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ = ∑ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ) ∧
      ((∀ i ∈ s, ∫ w, (e i w) ^ 2 ∂μ ≤ C * ∫ w, (Δ i w) ^ 4 ∂μ) →
        ∫ w, (∑ i ∈ s, e i w) ^ 2 ∂μ ≤ C * ∑ i ∈ s, ∫ w, (Δ i w) ^ 4 ∂μ) := by
  sorry

end OMA.S_mo_339867_c2
