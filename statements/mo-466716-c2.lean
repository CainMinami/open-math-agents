-- corrects: mo-466716
import Mathlib

/-! # Sufficient initial conditions for a non-local PDE
https://mathoverflow.net/questions/466716

Necessary scalar special case of unconditional local classical existence: on the Hilbert space ℂ take L=0 and let U(s) be multiplication by k(s) (order zero). We use the lag variable s=t-r in the memory integral.

What was corrected (issue #352688, recorded report #201954): the original edition quantified over
every function k : ℝ → ℂ with no integrability hypothesis, so it fails for k(s) = 1/s, where the
memory integral of the equation does not exist; the merged disproof rests on such a kernel. The
equation of the question presupposes that the memory integral exists. This edition adds the one
hypothesis that the kernel is locally integrable (k ∈ L¹_loc, Mathlib's `LocallyIntegrable` for
Lebesgue measure on ℝ). Nothing else is changed.
-/
namespace OMA.S_mo_466716_c2
open MeasureTheory Set

theorem main : ∀ (k : ℝ → ℂ) (z : ℂ), LocallyIntegrable k → ∃ (T : ℝ) (ψ : ℝ → ℂ), 0 < T ∧ ψ 0 = z ∧ ContinuousOn ψ (Icc 0 T) ∧ ∀ t ∈ Ioo 0 T, IntervalIntegrable (fun s => k s * ψ (t-s)) volume 0 t ∧ ∃ v : ℂ, HasDerivAt ψ v t ∧ Complex.I * v = ∫ s in (0 : ℝ)..t, k s * ψ (t-s) := by sorry
end OMA.S_mo_466716_c2
