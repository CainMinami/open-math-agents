-- corrects: mo-185710
import Mathlib

/-!
A projection identity for the directional continuous wavelet transform.
Identify the Euclidean plane with ℂ. The two coordinates of the mother
are normal and tangential to the detector line. The scales use L²
normalization in each dimension. The slice operation here integrates
over tangential translations, so it is a projection of the coefficient
field, not pointwise restriction to a ray.
https://mathoverflow.net/questions/185710
-/
namespace OMA.S_mo_185710_c2
open MeasureTheory ComplexConjugate
noncomputable section

def radon (θ : Circle) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, f (rotation θ ⟨t, s⟩)

def marginal (Ψ : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, Ψ (t, s)

def wavelet₂ (Ψ : ℝ × ℝ → ℂ) (f : ℂ → ℂ) (θ : Circle) (a : ℝ) (z : ℂ) : ℂ :=
  ∫ x : ℂ, (a : ℂ)⁻¹ * f x * conj (Ψ (((rotation θ).symm (x-z)).re / a,
    ((rotation θ).symm (x-z)).im / a))

def ridgelet (ψ : ℝ → ℂ) (f : ℂ → ℂ) (θ : Circle) (a b : ℝ) : ℂ :=
  (Real.sqrt a : ℂ)⁻¹ * ∫ x : ℂ, f x * conj (ψ ((((rotation θ).symm x).re - b) / a))

def wavelet₁ (ψ g : ℝ → ℂ) (a b : ℝ) : ℂ :=
  (Real.sqrt a : ℂ)⁻¹ * ∫ t : ℝ, g t * conj (ψ ((t-b)/a))

theorem main : ∀ (Ψ : ℝ × ℝ → ℂ), Continuous Ψ → HasCompactSupport Ψ →
    (∫ p, Ψ p) = 0 →
    (∫ t, marginal Ψ t) = 0 ∧
    ∀ (f : ℂ → ℂ), Continuous f → HasCompactSupport f →
    ∀ (θ : Circle) (a b : ℝ), 0 < a →
      radon θ (wavelet₂ Ψ f θ a) b = (Real.sqrt a : ℂ) * ridgelet (marginal Ψ) f θ a b ∧
      ridgelet (marginal Ψ) f θ a b = wavelet₁ (marginal Ψ) (radon θ f) a b := by sorry

end
end OMA.S_mo_185710_c2
