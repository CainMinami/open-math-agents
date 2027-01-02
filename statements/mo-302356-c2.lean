-- corrects: mo-302356
import Mathlib

/-!
Is this a pseudodifferential operator?, https://mathoverflow.net/questions/302356
Credit: @pankajarm
This is a partial answer: the model case M = ℝ, D = -i d/dx, where D² + 1 = 1 - d²/dx². Let P be the
Fourier multiplier on the Schwartz space with symbol m(ξ) = (1 + (2πξ)²)^(-1/2) (Mathlib's Fourier
transform, e^(-2πixξ), in which D has symbol 2πξ). Proved: m is a symbol of order -1, so P is a
pseudodifferential operator of order -1; P is symmetric and positive for the L² inner product and
P² inverts 1 - d²/dx² from both sides, so P is (D² + 1)^(-1/2) on Schwartz functions; but P does
not map compactly supported smooth functions to compactly supported ones. So the answer is yes for
operators on Schwartz functions and no if C_c^∞ → C_c^∞ is demanded literally. Other manifolds and
operators D are not covered; for the general case see Bazin's answer (Beals' characterization).
-/

namespace OMA.S_mo_302356_c2

open scoped SchwartzMap FourierTransform

/-- The symbol `(1 + (2πξ)²)^(-1/2)`. -/
noncomputable def m (ξ : ℝ) : ℝ := (1 + (2 * Real.pi * ξ) ^ 2) ^ (-(1 / 2) : ℝ)

/-- The operator with symbol `m` on Schwartz functions. -/
noncomputable def P : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ : ℝ => (m ξ : ℂ))

/-- `D² + 1 = 1 - d²/dx²` on Schwartz functions. -/
noncomputable def L (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  f - SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)

theorem main :
    (∀ k : ℕ, ∃ C : ℝ, ∀ ξ : ℝ, |iteratedDeriv k m ξ| ≤ C * (1 + |ξ|) ^ (-(1 + k) : ℝ)) ∧
    (∀ f ξ, 𝓕 (P f) ξ = (m ξ : ℂ) * 𝓕 f ξ) ∧
    (∀ f, L (P (P f)) = f ∧ P (P (L f)) = f) ∧
    (∀ f g, ∫ x, inner ℂ (P f x) (g x) = ∫ x, inner ℂ (f x) (P g x)) ∧
    (∀ f, 0 ≤ (∫ x, inner ℂ (f x) (P f x)).re) ∧
    ∃ f : 𝓢(ℝ, ℂ), HasCompactSupport f ∧ ¬ HasCompactSupport (P f) := by sorry

end OMA.S_mo_302356_c2
