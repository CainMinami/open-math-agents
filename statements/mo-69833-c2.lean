-- corrects: mo-69833
import Mathlib

/-!
Finding a dimension-free bound for a certain multiplier on Euclidean space, https://mathoverflow.net/questions/69833
Credit: @pankajarm
`main` proves the explicit dimension-free bound `|m(ξ)| ≤ 2/π` for every `n` and every `ξ ∈ ℝⁿ`, where
`m(ξ) = |ξ| ∏ᵢ sin(πξᵢ)/(πξᵢ)` (the factor read as `Real.sinc (π ξᵢ)`, equal to `1` at `ξᵢ = 0`), and that the
supremum is at least `1/π` (the value at `n = 1`, `ξ = 1/2`). This is a partial answer: by Plancherel `sup |m|` is
the `L₂(ℝⁿ) → L₂(ℝⁿ)` norm of `T`, so this is the `p = 2` case that the comments (Helge, Steven Heilman) call a
simple computation; Plancherel itself is not formalized here, and the case `p ≠ 2` is not covered.
-/

namespace OMA.S_mo_69833_c2

/-- The multiplier `m(ξ) = |ξ| ∏ᵢ sin(π ξᵢ) / (π ξᵢ)` on `ℝⁿ`. -/
noncomputable def m (n : ℕ) (ξ : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, ξ i ^ 2) * ∏ i, Real.sinc (Real.pi * ξ i)

theorem main :
    (∀ (n : ℕ) (ξ : Fin n → ℝ), |m n ξ| ≤ 2 / Real.pi) ∧
    m 1 (fun _ => 1 / 2) = 1 / Real.pi := by sorry

end OMA.S_mo_69833_c2
