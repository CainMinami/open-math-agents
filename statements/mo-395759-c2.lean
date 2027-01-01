-- corrects: mo-395759
import Mathlib

open Set Filter
open scoped ContDiff
namespace OMA.S_mo_395759_c2

/-!
MathOverflow 395759, including the edit. Can a modified graph flow work
for every smooth nonnegative initial graph with zero endpoint values?
The additive correction may depend on time and the entire spatial profile,
so in particular it may incorporate nonlocal curvature averages.
We ask only for convergence in L¹, without requiring length decrease.
-/

def CircularArc (a b : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc a b) ∧ g a = 0 ∧ g b = 0 ∧
  (∀ x ∈ Icc a b, 0 ≤ g x) ∧
  ∃ h k r : ℝ, 0 < r ∧ ∀ x ∈ Icc a b, (x - h)^2 + (g x - k)^2 = r^2

def Evolves (a b : ℝ) (correction : ℝ → (ℝ → ℝ) → ℝ → ℝ)
    (u : ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc a b, f 0 x = u x) ∧
  (∀ t : ℝ, 0 ≤ t → ContinuousOn (f t) (Icc a b) ∧
    f t a = 0 ∧ f t b = 0 ∧ (∀ x ∈ Icc a b, 0 ≤ f t x) ∧
    (∫ x in a..b, f t x) = ∫ x in a..b, u x) ∧
  (∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (f t) (Ioo a b) ∧
    ∀ x ∈ Ioo a b, HasDerivAt (fun s => f s x)
      (deriv (fun y => Real.arctan (deriv (f t) y)) x + correction t (f t) x) t) ∧
  ∃ g, CircularArc a b g ∧
    Tendsto (fun t => ∫ x in a..b, |f t x - g x|) atTop (nhds 0)

theorem main :
    ∀ a b : ℝ, a < b → ∃ correction, ∀ u : ℝ → ℝ,
      ContDiff ℝ ∞ u → u a = 0 → u b = 0 → (∀ x ∈ Icc a b, 0 ≤ u x) →
      ∃ f, Evolves a b correction u f := by
  sorry

end OMA.S_mo_395759_c2
