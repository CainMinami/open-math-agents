-- corrects: arxiv-1808.09393
import Mathlib

/-!
# Separated solutions of the crystal surface equation from the degenerate boundary value problem

Source: https://arxiv.org/abs/1808.09393
Credit: @pankajarm; the source is by Xiangsheng Xu.

The source reduces the equation ρ_t + ρ² Δ²(ρ³) = 0 with ρ = 0 and Δ(ρ³) = 0 on the boundary to
the boundary value problem ψ Δ²(ψ³) = λ in Ω, ψ = 0 and Δ(ψ³) = 0 on ∂Ω, by the ansatz
ρ(x, t) = A(t) ψ(x). Background result, one space dimension: for any λ > 0, a > 0 and any ψ on a
set Ω ⊆ ℝ with ψ (ψ³)'''' = λ there, the explicit A(t) = (a⁻⁴ + 4 λ t)^(-1/4) gives A(0) = a and a
function ρ = A ψ solving ρ_t + ρ² (ρ³)'''' = 0 at every x in Ω and t ≥ 0; moreover ρ vanishes
wherever ψ does and (ρ³)'' vanishes wherever (ψ³)'' does, so both boundary conditions carry over.
The meaning of the degenerate boundary condition (the open question) is not covered.
-/

namespace OMA.S_arxiv_1808_09393_c2

/-- The time factor `A(t) = (a⁻⁴ + 4 λ t)^(-1/4)`. -/
noncomputable def A (lam a t : ℝ) : ℝ := (a⁻¹ ^ 4 + 4 * lam * t) ^ (-(1 : ℝ) / 4)

theorem main :
    ∀ (lam a : ℝ) (Ω : Set ℝ) (ψ : ℝ → ℝ), 0 < lam → 0 < a →
      (∀ x ∈ Ω, ψ x * iteratedDeriv 4 (fun y => ψ y ^ 3) x = lam) →
      A lam a 0 = a ∧
      (∀ x ∈ Ω, ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s => A lam a s * ψ x)
          (-((A lam a t * ψ x) ^ 2 * iteratedDeriv 4 (fun y => (A lam a t * ψ y) ^ 3) x)) t) ∧
      (∀ x t, ψ x = 0 → A lam a t * ψ x = 0) ∧
      (∀ x t, iteratedDeriv 2 (fun y => ψ y ^ 3) x = 0 →
        iteratedDeriv 2 (fun y => (A lam a t * ψ y) ^ 3) x = 0) := by
  sorry

end OMA.S_arxiv_1808_09393_c2
