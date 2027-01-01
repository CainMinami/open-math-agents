-- corrects: mo-289493
import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_289493_c2

/-!
Stochastic Approximation in Reproducing Kernel Hilbert Space
https://mathoverflow.net/questions/289493

Does the classical convergence conclusion extend in the RKHS norm?
The separating evaluations identify H with functions on I. We include
Robbins–Monro steps, the conditional second moment bound and a.s. boundedness.
To specify the stable-equilibrium case, assume a strict quadratic Lyapunov
function V(u) = ⟪P u,u⟫ bounded below by c ‖u‖². The two mixed terms give
its derivative along the ODE. Thus zero is Lyapunov stable and the only
equilibrium. In finite dimensions compactness gives global attraction.
-/
theorem main : ∀ (I H Ω : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [m : MeasurableSpace Ω]
    (ev : I → H →L[ℝ] ℝ) (k : I → H),
    (∀ i u, ev i u = inner ℝ (k i) u) →
    Function.Injective (fun u : H => fun i => ev i u) →
    ∀ (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
      (x M : ℕ → Ω → H) (α : ℕ → ℝ) (h : H → H),
    (∃ L, LipschitzWith L h) → h 0 = 0 →
    (∃ (P : H →L[ℝ] H) (c : ℝ), 0 < c ∧
      (∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ (P u) u) ∧
      ∀ u, u ≠ 0 → inner ℝ (P (h u)) u + inner ℝ (P u) (h u) < 0) →
    (∀ t, 0 < α t) → Tendsto α atTop (𝓝 0) →
    Tendsto (fun n => ∑ t ∈ Finset.range n, α t) atTop atTop →
    Summable (fun t => α t ^ 2) →
    StronglyAdapted F x → StronglyAdapted F M →
    (∀ t, Integrable (M t) μ) →
    (∀ t, μ[M (t + 1) | F t] =ᵐ[μ] 0) →
    (∀ t, Integrable (fun ω => ‖M t ω‖ ^ 2) μ) →
    (∃ K : ℝ, 0 < K ∧ ∀ t, ∀ᵐ ω ∂μ,
      μ[fun w => ‖M (t + 1) w‖ ^ 2 | F t] ω ≤ K * (1 + ‖x t ω‖ ^ 2)) →
    (∀ t, ∀ᵐ ω ∂μ, x (t + 1) ω = x t ω + α t • (h (x t ω) + M (t + 1) ω)) →
    (∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ t, ‖x t ω‖ ≤ B) →
    (∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 0)) := by sorry

end OMA.S_mo_289493_c2
