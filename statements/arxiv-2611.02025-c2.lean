-- corrects: arxiv-2611.02025
import Mathlib

/-!
# The neck bound for configurations of any number of sites

Source: https://arxiv.org/abs/2611.02025 (Claudio Arezzo and Antonello Scardicchio, 2026), Section IV,
inequality (45) and Remark IV.4
Credit: @pankajarm

Notation of the paper: energy density `ε > 2`, `a = √(ε − 2)`; rescaled occupations `z_i = q_i / √N ≥ 0`
of the sites that carry the excess energy, with `∑ z_i ^ 2 = a ^ 2`. Site `0` is at the neck level
`a / √2`. Remark IV.4 says that (45) amounts to `‖z‖₁ ≥ ‖z‖₂² / ‖z‖∞` and rules out all multi-spike
configurations at once. `main` proves the resulting neck bound for configurations of any finite number
`m + 1` of sites (by `‖w‖₁ ≥ ‖w‖₂` for the sites other than site `0`):
(1) `∑ z_i ≥ √2 · a`; (2) equality holds exactly for the two-spike neck, one further site at `a / √2` and
all other sites empty.

This is a background result: a deterministic inequality on the paper's landscape. The paper's theorems
on the spectral gap and the equilibration time, and its conjecture that the lower bound
`(√2 − 1) √(ε − ε_c)` is sharp, are not covered.

Earlier edition. The edition arxiv-2611.02025 (flag of 2026-12-13, citing PR 179251) states the two-site
case: the minimum of `F(a/√2, z₂)` and the maximum of `Φ₁`. What is new here is the statement for any
number of sites and the equality case. Earlier work: the inequality and its meaning are the paper's
(Remark IV.4); no earlier Lean proof of the many-site form found.
-/

namespace OMA.S_arxiv_2611_02025_c2

theorem main :
    ∀ ε : ℝ, 2 < ε →
      let a := Real.sqrt (ε - 2)
      ∀ (m : ℕ) (z : Fin (m + 1) → ℝ), (∀ i, 0 ≤ z i) → z 0 = a / Real.sqrt 2 →
        ∑ i, z i ^ 2 = a ^ 2 →
        Real.sqrt 2 * a ≤ ∑ i, z i ∧
        (∑ i, z i = Real.sqrt 2 * a ↔
          ∃ j : Fin (m + 1), j ≠ 0 ∧ z j = a / Real.sqrt 2 ∧ ∀ i, i ≠ 0 → i ≠ j → z i = 0) := by sorry

end OMA.S_arxiv_2611_02025_c2
