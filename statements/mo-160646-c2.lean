-- corrects: mo-160646
import Mathlib

/-!
# Inverse of the polylogarithm
For every complex order we describe the branch through zero by series
reversion. The coefficients of the inverse start with b₀ = 0, b₁ = 1.
For m ≥ 2, the recursion in FormalMultilinearSeries.leftInv sums
−bₖ a_{j₁} ⋯ a_{jₖ} over ordered compositions of m with k < m parts,
where aⱼ = j^(-s) for positive j. Only the germ at zero is intended.
-/
namespace OMA.S_mo_160646_c2

open Filter FormalMultilinearSeries
open scoped Topology

noncomputable def coeffLi (s : ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ (-s)

noncomputable def polylog (s : ℂ) : ℂ → ℂ :=
  ofScalarsSum (coeffLi s)

noncomputable def reverted (s : ℂ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  (ofScalars ℂ (coeffLi s)).leftInv (ContinuousLinearEquiv.refl ℂ ℂ) 0

noncomputable def invLi (s : ℂ) : ℂ → ℂ := (reverted s).sum

theorem main : ∀ s : ℂ,
    HasFPowerSeriesAt (invLi s) (reverted s) 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), invLi s (polylog s z) = z) ∧
    (∀ᶠ w in 𝓝 (0 : ℂ), polylog s (invLi s w) = w) := by sorry

end OMA.S_mo_160646_c2
