-- corrects: mo-252973
import Mathlib

/-!
# Inhomogeneous approximation modulo a prime
https://mathoverflow.net/questions/252973

The criterion uses only the modular relations among the xᵢ. Each factor is
the unnormalized Fourier coefficient of the translated integer interval
[y - m, y + m], retaining multiplicities on reduction modulo p.
-/
namespace OMA.S_mo_252973_c2

open Finset ZMod

noncomputable def intervalCoeff {p : ℕ} [NeZero p] (m : ℕ) (y h : ZMod p) : ℂ :=
  stdAddChar (h * (y - (m : ZMod p))) *
    (if h = 0 then ((2 * m + 1 : ℕ) : ℂ)
     else (stdAddChar h ^ (2 * m + 1) - 1) / (stdAddChar h - 1))

theorem main : ∀ (p n : ℕ) [Fact p.Prime], 0 < n →
    ∀ (x y : Fin n → ZMod p), Function.Injective x → ∀ d : ℝ, 0 < d → d < 1 →
    ((∃ r : ZMod p, ∀ i, ∃ e : ℤ, |(e : ℝ)| ≤ d * p ∧ r * x i = y i + (e : ZMod p)) ↔
      (∑ h ∈ (univ : Finset (Fin n → ZMod p)).filter (fun h => ∑ i, h i * x i = 0),
        ∏ i, intervalCoeff ⌊d * p⌋₊ (y i) (h i)) ≠ 0) := by sorry

end OMA.S_mo_252973_c2
