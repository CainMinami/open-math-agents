-- corrects: mo-501971
import Mathlib

/-!
Futaki invariant as weight, https://mathoverflow.net/questions/501971
Credit: @pankajarm
Partial answer to Q1, real-variable model: `λ(s)` acts on `p̂ ∈ ℂᴺ` with real weights `r j`, and
`a j = |p̂ j|² ≥ 0` (not all `0`). Then `m t = log ‖λ(eᵗ) p̂‖² = log ∑ a j e^{2 r j t}` has
derivative `2 w t` with `w t = ∑ r j a j e^{2 r j t} / ∑ a j e^{2 r j t}` (the moment-map pairing),
and `w t → r₀` as `t → -∞` (i.e. `s → 0⁺`) and `w t → r₁` as `t → +∞`, where `r₀`, `r₁` are the
least and greatest weights with `a j > 0`: the weights of the limit points `lim λ(s) p`.
Q2 (comparing the two Futaki invariants) is not covered.
-/

namespace OMA.S_mo_501971_c2

open Filter Topology

/-- `‖λ(eᵗ) p̂‖² = ∑ a j e^{2 r j t}`. -/
noncomputable def knNorm {N : ℕ} (r a : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ j, a j * Real.exp (2 * r j * t)

/-- The moment-map pairing `∑ r j a j e^{2 r j t} / ∑ a j e^{2 r j t}`. -/
noncomputable def knWeight {N : ℕ} (r a : Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ j, r j * (a j * Real.exp (2 * r j * t))) / knNorm r a t

theorem main : ∀ (N : ℕ) (r a : Fin N → ℝ), (∀ j, 0 ≤ a j) → (∃ j, 0 < a j) →
    (∀ t, HasDerivAt (fun s => Real.log (knNorm r a s)) (2 * knWeight r a t) t) ∧
    (∀ r₀, (∀ j, 0 < a j → r₀ ≤ r j) → (∃ j, 0 < a j ∧ r j = r₀) →
      Tendsto (knWeight r a) atBot (𝓝 r₀)) ∧
    (∀ r₁, (∀ j, 0 < a j → r j ≤ r₁) → (∃ j, 0 < a j ∧ r j = r₁) →
      Tendsto (knWeight r a) atTop (𝓝 r₁)) := by sorry

end OMA.S_mo_501971_c2
