-- corrects: mo-474411
import Mathlib

namespace OMA.S_mo_474411_c2

open Set MeasureTheory

def D : Set ℝ := Ioc 0 1

def BC (x : ℝ → ℝ) : Prop :=
  ContinuousOn x D ∧ ∃ M : ℝ, ∀ t ∈ D, |x t| ≤ M

noncomputable def P (k : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, -k t s * x s

def Solves (k : ℝ → ℝ → ℝ) (f x : ℝ → ℝ) : Prop :=
  BC x ∧ ∀ t ∈ D, x t + (∫ s in Ioc 0 t, k t s * x s) = f t

/-- For each pair of starting points some two iterated transition laws
contract oscillation by a common factor. The iteration counts may depend
on both points, which is important near the singular endpoint. -/
def Overlap (k : ℝ → ℝ → ℝ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ t ∈ D, ∀ u ∈ D, ∃ n m : ℕ,
    ∀ x : ℝ → ℝ, BC x → ∀ B : ℝ, (∀ a ∈ D, ∀ b ∈ D, |x a - x b| ≤ B) →
      |(P k)^[n] x t - (P k)^[m] x u| ≤ r * B

/-- Sufficient conditions for MathOverflow 474411. The negative kernel
defines transition probabilities preserving continuity. A bounded weight
with geometric drift controls the forcing. No endpoint limit is imposed
on competing solutions.

Informal example illustrating the hypotheses. For a ≥ 1 take
k(t,s) = -a s^(a-1) / t^a. Substituting s = t v gives continuity
preservation by dominated convergence. For any b > 0, w(t) = C t^b
(C > 0) has drift factor a/(a+b), allowing any continuous forcing
dominated by w. In the coordinate -log t, each transition adds an
independent exponential of rate a. After n steps the two densities
are translates of the same Gamma(n,a) density by a fixed distance d.
Their L¹ distance is at most 2d times the peak density by unimodality.
That peak tends to zero by Stirling's formula, so for each pair one
can take equal sufficiently large step counts and r = 1/2 in Overlap
(subtract any one value of the test function before integrating). -/
theorem main : ∀ (k : ℝ → ℝ → ℝ) (f : ℝ → ℝ),
    ContinuousOn (fun p : ℝ × ℝ => k p.1 p.2) {p | 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} →
    ContinuousOn f D →
    (∀ t ∈ D, ∃ C : ℝ, ∀ s ∈ Ioc 0 t, |k t s| ≤ C) →
    (∀ t ∈ D, (∫ s in Ioc 0 t, k t s) = -1) →
    (∀ t ∈ D, ∀ s ∈ Ioc 0 t, k t s ≤ 0) →
    (∀ x, BC x → ContinuousOn (P k x) D) →
    (∃ w : ℝ → ℝ, BC w ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ t ∈ D, |f t| ≤ w t ∧ P k w t ≤ q * w t) →
    Overlap k →
    ∃ x, Solves k f x ∧ ∀ y, Solves k f y ↔ ∃ c : ℝ, ∀ t ∈ D, y t = x t + c := by sorry

end OMA.S_mo_474411_c2
