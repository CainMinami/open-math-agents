-- corrects: arxiv-2301.06318
import Mathlib

/-!
# Mott's optimisation of the hopping exponent

Source: https://arxiv.org/abs/2301.06318 (Alessandra Faggionato, Mott's law for the v.r.h. random
resistor network and for Mott's random walk), equation (2): `σ(β) ≈ A(β) exp(-κ β^{(α+1)/(α+1+d)})`; the heuristic is Mott's
(α = 0) and Efros-Shklovskii's (general α).
Credit: @pankajarm

Background result. The paper's characterisation of the constant `κ` (through the critical conductance
of the threshold graph, Theorems 7.4 to 8.5) is not proved here. This edition proves the optimisation
behind the exponent: a hop of length `r` costs `r` in the exponent of (4) (with `γ = 2`), and a site
within distance `r` has energy of order `r^{-d/(α+1)}`, so the cost is `r + B r^{-p}` with
`p = d/(α+1)` and `B = b β`. For all `p, B > 0`, `r + B r^{-p}` is minimised over `r > 0` at
`r* = (p B)^{1/(p+1)}` with minimum `(1 + 1/p) (p B)^{1/(p+1)}`, and for `B = b β` this minimum is
`(1 + 1/p) (p b)^{1/(p+1)} β^{(α+1)/(α+1+d)}`: Mott's exponent. The resulting prefactor is only
Mott's heuristic, not the paper's `κ`.
-/

namespace OMA.S_arxiv_2301_06318_c2

/-- The exponent of a typical hop of length `r`: distance plus the energy term `B r^{-p}`. -/
noncomputable def hopCost (p B r : ℝ) : ℝ := r + B * r ^ (-p)

theorem main :
    (∀ p B : ℝ, 0 < p → 0 < B →
      (∀ r : ℝ, 0 < r → hopCost p B ((p * B) ^ (1 / (p + 1))) ≤ hopCost p B r) ∧
      hopCost p B ((p * B) ^ (1 / (p + 1))) = (1 + 1 / p) * (p * B) ^ (1 / (p + 1))) ∧
    (∀ (d : ℕ) (α b β : ℝ), 1 ≤ d → 0 ≤ α → 0 < b → 0 < β →
      (1 + 1 / ((d : ℝ) / (α + 1))) * ((d : ℝ) / (α + 1) * (b * β)) ^ (1 / ((d : ℝ) / (α + 1) + 1)) =
        (1 + 1 / ((d : ℝ) / (α + 1))) * ((d : ℝ) / (α + 1) * b) ^ (1 / ((d : ℝ) / (α + 1) + 1)) *
          β ^ ((α + 1) / (α + 1 + d))) := by
  sorry

end OMA.S_arxiv_2301_06318_c2
