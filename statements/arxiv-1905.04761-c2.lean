-- corrects: arxiv-1905.04761
import Mathlib

/-!
# Orbit space of the local model of a complexity-one torus action

Source: https://arxiv.org/abs/1905.04761
Credit: @pankajarm; the question is by Anton Ayzenberg and Vladislav Cherepanov (source).

Background result on the local model near a fixed point. The torus `T^(n-1) = {t ∈ T^n : ∏ tᵢ = 1}`
acts on `ℂ^n` coordinatewise. Part 1: two points lie in one orbit exactly when their coordinates
have equal norms and equal products. Part 2 (for `n ≥ 1`): the values `(‖zᵢ‖ᵢ, ∏ zᵢ)` fill exactly
the set of `(a, c)` with `a ≥ 0` and `‖c‖ = ∏ aᵢ`, so the orbit space is modelled by that set.
The global question about `X^(2n)/T^(n-1)` for equivariantly formal actions is not covered.
-/

namespace OMA.S_arxiv_1905_04761_c2

/-- `w` is obtained from `z` by an element `t` of the torus `T^(n-1)` (unit coordinates, product one). -/
def SameOrbit (n : ℕ) (z w : Fin n → ℂ) : Prop :=
  ∃ t : Fin n → ℂ, (∀ i, ‖t i‖ = 1) ∧ ∏ i, t i = 1 ∧ ∀ i, w i = t i * z i

theorem main :
    (∀ (n : ℕ) (z w : Fin n → ℂ),
      SameOrbit n z w ↔ ((∀ i, ‖w i‖ = ‖z i‖) ∧ ∏ i, w i = ∏ i, z i)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → ℝ) (c : ℂ),
      ((∃ z : Fin n → ℂ, (∀ i, ‖z i‖ = a i) ∧ ∏ i, z i = c) ↔
        ((∀ i, 0 ≤ a i) ∧ ‖c‖ = ∏ i, a i))) := by
  sorry

end OMA.S_arxiv_1905_04761_c2
