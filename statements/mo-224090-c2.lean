-- corrects: mo-224090
import Mathlib

/-!
# A modification of Minty's trick

Source: https://mathoverflow.net/questions/224090
Credit: @marcusbuffett, @yhay81

Correction of `mo-224090`: the parent statement took an arbitrary bijection
`g : ℝ ≃ ℝ` without continuity or `g 0 = 0`, and omitted `MemLp a 2 μ` and
measurability of `b`. This allowed a trivial disproof via `a = b = 0` and
`g.symm x = x + 1`.

This corrected edition assumes `g : ℝ ≃ₜ ℝ` is a homeomorphism with `g 0 = 0`,
`MemLp a 2 μ`, and `AEStronglyMeasurable b μ`, and states that if `a, b ≥ 0`
a.e. on `(0, T)` satisfy
`0 ≤ ∫ t in (0, T), (a t - |w t|) * (b t - g.symm |w t|)`
for every `w ∈ L²(0, T)` (with the integrand integrable), then
`b t = g.symm (a t)` almost everywhere on `(0, T)`.

Not covered: non-invertible or multivalued maximal monotone maps `g`, and
infinite-dimensional generalizations beyond `L²(0, T)`.
-/

namespace OMA.S_mo_224090_c2

open MeasureTheory

theorem main : ∀ (T : ℝ), 0 < T → ∀ (a b : ℝ → ℝ) (g : ℝ ≃ₜ ℝ),
    let μ := volume.restrict (Set.Ioo 0 T)
    g 0 = 0 →
    MemLp a 2 μ →
    AEStronglyMeasurable b μ →
    (∀ᵐ t ∂μ, 0 ≤ a t) →
    (∀ᵐ t ∂μ, 0 ≤ b t) →
    (∀ w : ℝ → ℝ, MemLp w 2 μ →
      Integrable (fun t ↦ (a t - |w t|) * (b t - g.symm |w t|)) μ ∧
      0 ≤ ∫ t, (a t - |w t|) * (b t - g.symm |w t|) ∂μ) →
    ∀ᵐ t ∂μ, b t = g.symm (a t) := by
  sorry

end OMA.S_mo_224090_c2
