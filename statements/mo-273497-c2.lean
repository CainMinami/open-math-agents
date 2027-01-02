-- corrects: mo-273497
import Mathlib

/-!
MathOverflow 273497. Parametrize the rectifiable Jordan curve on [0,1],
and take G to be the bounded complementary component. Φ and ψ are the
two directions of the biholomorphism. For either holomorphic square root s
of Φ', the residue for n = k+1 is the k-th Taylor coefficient in disk
coordinates, since ψ' = 1/(s ∘ ψ)^2. We specify the residue by integration
on every sufficiently small positively oriented circle.
-/
namespace OMA.S_mo_273497_c2
open Filter Topology Set Metric Complex Real

def JordanInterior (γ : ℝ → ℂ) (G : Set ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1) ∧
  γ 0 = γ 1 ∧ InjOn γ (Ico 0 1) ∧ IsOpen G ∧ Bornology.IsBounded G ∧
  ∃ b ∈ G, G = connectedComponentIn (γ '' Icc 0 1)ᶜ b

theorem main : ∀ (γ : ℝ → ℂ) (G : Set ℂ) (Φ ψ s : ℂ → ℂ) (a w : ℂ) (k : ℕ),
    JordanInterior γ G →
    AnalyticOnNhd ℂ Φ G → AnalyticOnNhd ℂ ψ (ball 0 1) →
    MapsTo Φ G (ball 0 1) → MapsTo ψ (ball 0 1) G →
    LeftInvOn ψ Φ G → LeftInvOn Φ ψ (ball 0 1) →
    AnalyticOnNhd ℂ s G → (∀ z ∈ G, s z ^ 2 = deriv Φ z) →
    a ∈ ball (0 : ℂ) 1 → w ∈ G → w ≠ ψ a →
    ∃ P : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesAt (fun u => 1 / (s (ψ u) ^ 3 * (ψ u - w))) P a ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        (∮ z in C(ψ a, r), 1 / ((Φ z - a) ^ (k+1) * s z * (z - w))) =
          P.coeff k * (2 * Real.pi * Complex.I) := by sorry

end OMA.S_mo_273497_c2
