-- corrects: arxiv-2010.12058
import Mathlib

/-!
An overview of block Gram-Schmidt methods and their stability properties,
https://arxiv.org/abs/2010.12058 (Carson, Lund, Rozložník, Thomas). Credit: @pankajarm

Background result for the Pythagorean variant of block classical Gram-Schmidt (BCGS-PIP), in the
form used for its loss-of-orthogonality analysis. One step: `P` has orthonormal columns,
`S = Pᵀ X`, `W = X - P S`, and the diagonal block `R` comes from a Cholesky factorization of
`XᵀX - SᵀS` made with an error `E`, that is `RᵀR = XᵀX - SᵀS - E`; the new block is `Q = W R⁻¹`.
`main` proves `PᵀQ = 0`, and that if `|wᵀEw| ≤ δ|w|²` and `σ²|w|² ≤ |Ww|²` for all `w`, with
`0 ≤ δ < σ²`, then `| |Qv|² - |v|² | ≤ δ/(σ² - δ) |v|²` for all `v`: the loss of orthogonality of
`Q` is at most `δ/(σ² - δ)`. Rounding errors in `S`, `W` and in earlier blocks, and the full
floating-point analysis of the algorithm, are not covered.
-/

namespace OMA.S_arxiv_2010_12058_c2

open Matrix

/-- One BCGS-PIP step with an inexact Cholesky factor: exact orthogonality to the old basis, and
loss of orthogonality within the new block at most `δ / (σ² - δ)`. -/
theorem main : ∀ (n p s : ℕ) (P : Matrix (Fin n) (Fin p) ℝ) (X : Matrix (Fin n) (Fin s) ℝ)
    (R E : Matrix (Fin s) (Fin s) ℝ) (δ σ2 : ℝ),
    Pᵀ * P = 1 → IsUnit R.det →
    Rᵀ * R = Xᵀ * X - (Pᵀ * X)ᵀ * (Pᵀ * X) - E →
    0 ≤ δ → δ < σ2 →
    (∀ w : Fin s → ℝ, |w ⬝ᵥ (E *ᵥ w)| ≤ δ * (w ⬝ᵥ w)) →
    (∀ w : Fin s → ℝ, σ2 * (w ⬝ᵥ w) ≤
      ((X - P * (Pᵀ * X)) *ᵥ w) ⬝ᵥ ((X - P * (Pᵀ * X)) *ᵥ w)) →
    let Q := (X - P * (Pᵀ * X)) * R⁻¹
    Pᵀ * Q = 0 ∧
      ∀ v : Fin s → ℝ, |(Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) - v ⬝ᵥ v| ≤ δ / (σ2 - δ) * (v ⬝ᵥ v) := by
  sorry

end OMA.S_arxiv_2010_12058_c2
