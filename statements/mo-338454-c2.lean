-- corrects: mo-338454
import Mathlib

namespace OMA.S_mo_338454_c2

open MeasureTheory Set

/-!
MathOverflow 338454, sufficient-condition version.
The continuation F has a pole of arbitrary positive order n+1 at zero,
encoded by its holomorphic numerator G, nonzero at zero.
A sufficient condition on f is a C² initial segment followed by a constant
tail. The derivative may jump at T. The conclusion gives ε = 1.
-/
theorem main :
    ∀ (f : ℝ → ℝ) (σ₀ : ℝ) (F : ℂ → ℂ), 0 < σ₀ →
    f 0 = 0 →
    (∀ R : ℝ, 0 < R → {x ∈ Ioo 0 R | ¬ DifferentiableAt ℝ f x}.Finite) →
    BoundedVariationOn (deriv f) (Ici 0) →
    (∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun x : ℝ => Complex.exp (-s * x) * (f x : ℂ)) (Ioi 0) ∧
      F s = ∫ x : ℝ in Ioi 0, Complex.exp (-s * x) * (f x : ℂ)) →
    (∃ (n : ℕ) (G : ℂ → ℂ), AnalyticOnNhd ℂ G {s | -σ₀ < s.re} ∧ G 0 ≠ 0 ∧
      ∀ s : ℂ, -σ₀ < s.re → s ≠ 0 → F s = G s / s ^ (n + 1)) →
    (∃ (T : ℝ) (g h : ℝ → ℝ), 0 < T ∧ ContinuousOn f (Icc 0 T) ∧
      Continuous g ∧ Continuous h ∧
      (∀ x ∈ Ioo 0 T, HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x) ∧
      ∀ x ≥ T, f x = f T) →
    ∀ σ : ℝ, -σ₀ < σ → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ |t| →
      ‖F ((σ : ℂ) + t * Complex.I)‖ ≤ C / |t| ^ 2 := by sorry

end OMA.S_mo_338454_c2
