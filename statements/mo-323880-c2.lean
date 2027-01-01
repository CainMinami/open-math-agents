-- corrects: mo-323880
import Mathlib

/-!
A sufficient condition for the Dirichlet wave problem on the closed strip.
The initial profiles admit smooth extensions odd about both endpoints.
The load has finite spatial sine spectrum with arbitrary smooth time
coefficients (including resonant forcing). No bound on the spectrum or
on the time horizon is imposed. We construct a jointly C³ solution.
-/
namespace OMA.S_mo_323880_c2
open scoped ContDiff

theorem main : ∀ (ρ E T : ℝ), 0 < ρ → 0 < E → 0 < T →
    ∀ (p q : ℝ → ℝ) (f : ℝ × ℝ → ℝ),
    ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
    ContDiffOn ℝ ∞ f (Set.Icc 0 1 ×ˢ Set.Icc 0 T) →
    p 0 = 0 → p 1 = 0 →
    (∀ a : ℝ, a = 0 ∨ a = 1 → ∀ y : ℝ,
      p (a - y) = -p (a + y) ∧ q (a - y) = -q (a + y)) →
    ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℝ),
    (∀ n ∈ s, ContDiff ℝ ∞ (g n)) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) T,
      f (x,t) = ∑ n ∈ s, Real.sin (((n : ℝ) + 1) * Real.pi * x) * g n t) →
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 3 u (Set.Icc 0 1 ×ˢ Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, u (0,t) = 0 ∧ u (1,t) = 0) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u (x,0) = p x ∧
        deriv (fun t => u (x,t)) 0 = q x) ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioc (0 : ℝ) T,
        ρ * deriv (deriv (fun r => u (x,r))) t -
        E * deriv (deriv (fun y => u (y,t))) x = f (x,t) := by
  sorry
end OMA.S_mo_323880_c2
