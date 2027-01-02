-- corrects: arxiv-2003.03889
import Mathlib

/-!
# SBP implies A-stability for the weakly imposed initial condition

Source: https://arxiv.org/abs/2003.03889
Credit: @pankajarm; the heuristic that summation by parts underlies provably stable methods is
from Hendrik Ranocha and Jan Nordström; the SAT-SBP time scheme is due to Nordström and Lundquist.

Take a first derivative SBP operator in time (`M` symmetric positive definite,
`M D + (M D)ᵀ = t_R t_Rᵀ - t_L t_Lᵀ`) and Dahlquist's test equation `u' = λ u`, `u(0) = u₀`,
with initial condition imposed by a penalty: `M D u = λ M u + t_L (u₀ - t_Lᵀ u)`. Complex
`u = a + i b`, `λ = α + i β`, `u₀ = p + i q` are written in real and imaginary parts. This is a
partial answer: it proves that the SBP property alone forces `|t_Rᵀ u| ≤ |u₀|` whenever
`α ≤ 0` (A-stability), one precise instance of SBP giving stability. The paper's new schemes with
strongly imposed initial conditions and any general converse are not covered.
-/

namespace OMA.S_arxiv_2003_03889_c2

open Matrix

/-- `D` is a first derivative SBP operator with norm matrix `M` and boundary vectors `tL`, `tR`. -/
def IsSBP {s : ℕ} (D M : Matrix (Fin s) (Fin s) ℝ) (tL tR : Fin s → ℝ) : Prop :=
  M.PosDef ∧ M * D + (M * D)ᵀ = vecMulVec tR tR - vecMulVec tL tL

theorem main : ∀ (s : ℕ) (D M : Matrix (Fin s) (Fin s) ℝ) (tL tR : Fin s → ℝ),
    IsSBP D M tL tR → ∀ (α β p q : ℝ) (a b : Fin s → ℝ), α ≤ 0 →
    M *ᵥ (D *ᵥ a) = α • (M *ᵥ a) - β • (M *ᵥ b) + (p - tL ⬝ᵥ a) • tL →
    M *ᵥ (D *ᵥ b) = β • (M *ᵥ a) + α • (M *ᵥ b) + (q - tL ⬝ᵥ b) • tL →
    (tR ⬝ᵥ a) ^ 2 + (tR ⬝ᵥ b) ^ 2 ≤ p ^ 2 + q ^ 2 := by
  sorry

end OMA.S_arxiv_2003_03889_c2
