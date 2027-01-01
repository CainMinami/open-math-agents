-- corrects: mo-285278
import Mathlib

/-!
A sufficient criterion for both questions of https://mathoverflow.net/questions/285278.
Use the sup norm on finite-dimensional real space. The weighted sums of the
noise are coordinatewise L¹-bounded martingales (their increments are the
martingale differences scaled by the positive deterministic step sizes).
A path need only visit the inner half of a contracting ball
arbitrarily late. The center can depend on the sample.
-/
namespace OMA.S_mo_285278_c2
open Filter MeasureTheory
open scoped Topology NNReal

abbrev State (d : ℕ) := Fin d → ℝ

def Stable {d : ℕ} (h : State d → State d) (z : State d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u : ℝ → State d, ‖u 0 - z‖ < δ →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (h (u t)) t) →
      ∀ t : ℝ, 0 ≤ t → ‖u t - z‖ < ε

noncomputable def noiseSum {d : ℕ} {Ω : Type} (α : ℕ → ℝ)
    (M : ℕ → Ω → State d) (n : ℕ) (ω : Ω) : State d :=
  ∑ k ∈ Finset.range n, α k • M k ω

theorem main :
    ∀ (d : ℕ) (Ω : Type) [m : MeasurableSpace Ω] (μ : Measure Ω)
      [p : IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
      (h : State d → State d) (α : ℕ → ℝ) (θ M : ℕ → Ω → State d),
    (∃ K, LipschitzWith K h) →
    (∃ a b, a ≠ b ∧ h a = 0 ∧ h b = 0) →
    (∀ n, 0 < α n) →
    Tendsto (fun n => ∑ k ∈ Finset.range n, α k) atTop atTop →
    Summable (fun n => (α n)^2) →
    StronglyAdapted ℱ θ →
    (∀ i : Fin d, Martingale (fun n ω => noiseSum α M n ω i) ℱ μ) →
    (∀ i : Fin d, ∃ B : ℝ≥0, ∀ n,
      eLpNorm (fun ω => noiseSum α M n ω i) 1 μ ≤ B) →
    (∀ᵐ ω ∂μ, ∀ n, θ (n+1) ω = θ n ω + α n • (h (θ n ω) + M n ω)) →
    (∀ᵐ ω ∂μ, ∃ (z : State d) (r q : ℝ), 0 < r ∧ 0 ≤ q ∧ q < 1 ∧
      (∀ x, ‖x - z‖ ≤ r → ‖x - z + h x‖ ≤ q * ‖x - z‖) ∧
      (∃ᶠ n in atTop, ‖θ n ω - z‖ ≤ r / 2)) →
    ∀ᵐ ω ∂μ, ∃ z, h z = 0 ∧ Stable h z ∧
      Tendsto (fun n => θ n ω) atTop (𝓝 z) := by sorry

end OMA.S_mo_285278_c2
