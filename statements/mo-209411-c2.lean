-- corrects: mo-209411
import Mathlib

/-!
Dilation of positive operators into martingales, https://mathoverflow.net/questions/209411
Credit: @pankajarm
Background result: the operator facts behind Rota's theorem, for a finite reversible chain `P` with weights `w`
(`w i > 0`, `P` stochastic, `w i P i j = w j P j i`) and `ip w g h = ∑ w i g i h i` (the `L²(w)` inner product):
`P` is self-adjoint; `P` is an `L²(w)` contraction; `ip f (P^(2n) f) = ‖P^n f‖²`, so it is `≥ 0`; and it is
nonincreasing in `n`. What Rota means by "dilation" and the martingale construction itself are not covered.
-/

namespace OMA.S_mo_209411_c2

open Matrix

def ip {N : ℕ} (w g h : Fin N → ℝ) : ℝ := ∑ i, w i * g i * h i

theorem main : ∀ (N : ℕ) (P : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ),
    (∀ i, 0 < w i) → (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) →
    (∀ i j, w i * P i j = w j * P j i) →
    (∀ g h : Fin N → ℝ, ip w g (P *ᵥ h) = ip w (P *ᵥ g) h) ∧
    (∀ g : Fin N → ℝ, ip w (P *ᵥ g) (P *ᵥ g) ≤ ip w g g) ∧
    (∀ (f : Fin N → ℝ) (n : ℕ), ip w f ((P ^ (2 * n)) *ᵥ f) = ip w ((P ^ n) *ᵥ f) ((P ^ n) *ᵥ f)) ∧
    (∀ (f : Fin N → ℝ) (n : ℕ), 0 ≤ ip w f ((P ^ (2 * n)) *ᵥ f)) ∧
    (∀ (f : Fin N → ℝ) (n : ℕ),
      ip w f ((P ^ (2 * (n + 1))) *ᵥ f) ≤ ip w f ((P ^ (2 * n)) *ᵥ f)) := by
  sorry

end OMA.S_mo_209411_c2
