-- corrects: mo-435157
import Mathlib
/-!
# Short selection in the space of subsets
Source: https://mathoverflow.net/questions/435157
Adapted from the statement by @Aryan-Poonacha.
The witness must be nonempty. The retraction need only fix singletons.
-/
namespace OMA.S_mo_435157_c2

open TopologicalSpace

def nice (X : Type) [MetricSpace X] : Prop :=
  ∃ p : NonemptyCompacts X → X, LipschitzWith 1 p ∧
    ∀ (x : X) (A : NonemptyCompacts X), (A : Set X) = {x} → p A = x

def geodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Set.Icc (0 : ℝ) 1 → X,
    γ ⟨0, le_rfl, zero_le_one⟩ = x ∧ γ ⟨1, zero_le_one, le_rfl⟩ = y ∧
    ∀ s t, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist x y

def metricInjective (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (S : Set Y) (f : S → X), LipschitzWith 1 f →
    ∃ g : Y → X, LipschitzWith 1 g ∧ ∀ a : S, g a.val = f a

theorem main : ∃ (X : Type) (m : MetricSpace X),
    letI : MetricSpace X := m
    Nonempty X ∧ nice X ∧ CompactSpace X ∧ geodesic X ∧ ¬ metricInjective X := by
  sorry
end OMA.S_mo_435157_c2
