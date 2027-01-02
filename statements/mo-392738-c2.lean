-- corrects: mo-392738
import Mathlib

namespace OMA.S_mo_392738_c2

open Filter Topology

/-- Does some smooth, rapidly decaying cutoff family with a growing truncation
recover every analytic continuation on a connected open domain containing the
unit disk? The cutoff is smooth in the index, tends to one at each fixed index
and decays faster than any inverse power for each positive parameter.
Continuation in the domain may go around singularities.
Source: https://mathoverflow.net/questions/392738 -/
theorem main :
    ∃ (η : ℝ → ℝ → ℝ) (G : ℝ → ℕ),
      (∀ ε > 0, ContDiff ℝ (⊤ : ℕ∞) (fun t => η t ε)) ∧
      (∀ ε > 0, ∀ t ≥ 0, 0 ≤ η t ε ∧ η t ε ≤ 1) ∧
      (∀ ε > 0, ∀ k : ℕ, Tendsto (fun t => t ^ k * η t ε) atTop (𝓝 0)) ∧
      (∀ n : ℕ, Tendsto (fun ε => η n ε) (𝓝[>] 0) (𝓝 1)) ∧
      Tendsto G (𝓝[>] 0) atTop ∧
      ∀ (a : ℕ → ℂ) (U : Set ℂ) (f : ℂ → ℂ) (x : ℂ),
        IsOpen U → IsConnected U → (∀ z : ℂ, ‖z‖ < 1 → z ∈ U) →
        AnalyticOnNhd ℂ f U →
        (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => a n * z ^ n) (f z)) →
        x ∈ U → 1 < ‖x‖ →
        Tendsto (fun ε : ℝ => ∑ n ∈ Finset.range (G ε + 1),
          (η n ε : ℂ) * a n * x ^ n) (𝓝[>] 0) (𝓝 (f x)) := by sorry

end OMA.S_mo_392738_c2
