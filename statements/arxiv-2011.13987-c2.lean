-- corrects: arxiv-2011.13987
import Mathlib

/-!
# Heisenberg-type algebras with centre of dimension at least 2 have horizontal dimension divisible by 4

Source: https://arxiv.org/abs/2011.13987
Credit: @pankajarm; paper by Roberto Bramati, Paolo Ciatti, John Green, James Wright.

Background result delimiting the class of groups left open by the question. In orthonormal
coordinates a Heisenberg-type structure with horizontal dimension `d₁` and centre dimension `d₂`
is a linear map `μ ↦ J μ` into real `d₁ × d₁` matrices with `J μ * J μ = -|μ|² • 1`. We prove:
if `d₂ ≥ 2` such a map forces `4 ∣ d₁` (two anticommuting complex structures make `ℝ^{d₁}` a
module over the quaternions). Hence two-step groups with `d₂ ≥ 2` and `4 ∤ d₁` (for instance
`d₁ = 6`, `d₂ = 2`) are not of Heisenberg type, so the paper's sharp results do not apply to
them. The minimal smoothness for such groups is not covered.
-/

namespace OMA.S_arxiv_2011_13987_c2

theorem main : ∀ (d₁ d₂ : ℕ), 2 ≤ d₂ →
    ∀ J : (Fin d₂ → ℝ) →ₗ[ℝ] Matrix (Fin d₁) (Fin d₁) ℝ,
      (∀ μ, J μ * J μ = -(∑ i, μ i ^ 2) • (1 : Matrix (Fin d₁) (Fin d₁) ℝ)) →
      4 ∣ d₁ := by
  sorry

end OMA.S_arxiv_2011_13987_c2
