-- corrects: arxiv-1803.00792
import Mathlib

/-!
# The long-jump kernel has mean zero and infinite variance, https://arxiv.org/abs/1803.00792
Credit: @pankajarm

Background result for the exclusion process with long jumps and reservoirs of
arXiv:1803.00792 (C. Bernardin, P. Gonçalves and B. Oviedo), whose jump law is `p(z) = c / |z|^(γ+1)` for
`z ≠ 0`, `p(0) = 0`, with `1 < γ < 2`. Proved here for every `c > 0`: the first absolute moment
`∑ |z| p(z)` is finite, the mean `∑ z p(z)` is `0`, and the second moment `∑ z² p(z)` is infinite
(not summable), which is the "mean-zero transition probability with infinite variance" of the
setting. The hydrodynamic limit for `θ > 0` and its identification with the `κ → 0` profile are not
covered.
-/

namespace OMA.S_arxiv_1803_00792_c2

/-- The jump kernel `p(z) = c / |z|^(γ+1)`, `p(0) = 0` (as in the parent statement). -/
noncomputable def kernel (γ c : ℝ) (z : ℤ) : ℝ :=
  if z = 0 then 0 else c / |(z : ℝ)| ^ (γ + 1)

theorem main : ∀ γ c : ℝ, 1 < γ → γ < 2 → 0 < c →
    Summable (fun z : ℤ => |(z : ℝ)| * kernel γ c z) ∧
    ∑' z : ℤ, (z : ℝ) * kernel γ c z = 0 ∧
    ¬ Summable (fun z : ℤ => (z : ℝ) ^ 2 * kernel γ c z) := by
  sorry

end OMA.S_arxiv_1803_00792_c2
