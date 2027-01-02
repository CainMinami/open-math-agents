-- corrects: mo-236813
import Mathlib

/-!
MathOverflow 236813. Integrating out the delta constraint gives successive
Lebesgue convolutions, with the first factor indexed by zero. Densities on
positive energies can be extended by zero. No identical-law or mass
normalization assumption is needed.

At E = N ε, divide the convolution by the exponential matching its value
and first derivative there. The criterion on the input densities is that
this quotient becomes flat to every positive order at that point. It uses
no logarithmic derivatives and allows unbounded slopes. Regularity is
required only eventually for each fixed order along the ray.
-/

namespace OMA.S_mo_236813_c2

open Filter MeasureTheory
open scoped Topology
noncomputable section

def density (Ω : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | 1 => Ω 0
  | n + 2 => fun E => ∫ t : ℝ, density Ω (n + 1) (E - t) * Ω (n + 1) t

def tilt (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  f x / f a * Real.exp (-(deriv f a / f a) * (x - a))

theorem main : ∀ (Ω : ℕ → ℝ → ℝ) (ε : ℝ), 0 < ε →
    (∀ i, Measurable (Ω i)) → (∀ i x, 0 ≤ Ω i x) →
    (∀ (n : ℕ) (E : ℝ), Integrable
      (fun t : ℝ => density Ω (n + 1) (E - t) * Ω (n + 1) t)) →
    (∀ᶠ N : ℕ in atTop, 0 < density Ω N (N * ε)) →
    (∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ContDiffAt ℝ k (density Ω N) (N * ε)) →
    ((∀ k : ℕ, 2 ≤ k → Tendsto
      (fun N : ℕ => iteratedDeriv k (fun E => Real.log (density Ω N E)) (N * ε))
      atTop (𝓝 0)) ↔
    (∀ k : ℕ, 1 ≤ k → Tendsto
      (fun N : ℕ => iteratedDeriv k (tilt (density Ω N) (N * ε)) (N * ε))
      atTop (𝓝 0))) := by sorry

end
end OMA.S_mo_236813_c2
