-- corrects: mo-145804
import Mathlib

/-!
Following Lucia's comment on https://mathoverflow.net/questions/145804,
ordinary divergence at one half rules out every power saving over square-root
cancellation in the Mertens function. The term at zero is zero by convention.
-/
namespace OMA.S_mo_145804_c2

open Filter Finset Topology Asymptotics

theorem main :
    (¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 0 N,
      (ArithmeticFunction.moebius n : ℝ) / Real.sqrt n) atTop (𝓝 L)) →
    ∀ r : ℝ, r < 1 / 2 →
      ¬ (fun N : ℕ ↦ ∑ n ∈ Icc 0 N, (ArithmeticFunction.moebius n : ℝ))
        =O[atTop] (fun N ↦ (N : ℝ) ^ r) := by sorry

end OMA.S_mo_145804_c2
