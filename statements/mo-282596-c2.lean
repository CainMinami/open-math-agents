-- corrects: mo-282596
import Mathlib

/-!
# Characterisation of bell-shaped functions and derivative interlacing
https://mathoverflow.net/questions/282596

We give differential tests on the whole real line. At each order the test
only compares signs of values of the function and its second derivative
at stationary points. It requires neither locating consecutive roots nor
counting them. The sign may depend on the order. For example cosh has
a positive minimum and no zeros, so one must allow the positive sign.

For interlacing we count the inherited zeros separately. At a zero of
order m the derivative automatically has order m - 1, by the shift of
the derivative sequence. A flat zero stays flat. Thus we count the new
zeros of the derivative on the components where the function is nonzero.
These must be simple, one on each bounded component and at most one on
each unbounded component, also when the component is the whole line.
-/

namespace OMA.S_mo_282596_c2

open Filter Set
open scoped Topology ContDiff

def HasZeros (g : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ (s : Finset ℝ) (m : ℝ → ℕ), (∀ x, x ∈ s ↔ g x = 0) ∧
    (∀ x ∈ s, 0 < m x ∧ (∀ j < m x, iteratedDeriv j g x = 0) ∧
      iteratedDeriv (m x) g x ≠ 0) ∧ (∑ x ∈ s, m x) = n

def Decays (f : ℝ → ℝ) : Prop :=
  Tendsto f atBot (𝓝 0) ∧ Tendsto f atTop (𝓝 0)

def BellShaped (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ Decays f ∧ ∀ n : ℕ, HasZeros (iteratedDeriv n f) n

def Interlaces (g : ℝ → ℝ) : Prop :=
  (∀ x, g x ≠ 0 → deriv g x = 0 → deriv (deriv g) x ≠ 0) ∧
  (∀ a b : ℝ, a < b → g a = 0 → g b = 0 → (∀ x ∈ Ioo a b, g x ≠ 0) →
    ∃ x ∈ Ioo a b, deriv g x = 0) ∧
  (∀ a b : ℝ, a < b → (∀ x ∈ Icc a b, g x ≠ 0) →
    deriv g a = 0 → deriv g b ≠ 0)

def DerivativeInterlacing (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, Interlaces (iteratedDeriv n f)

def SignTest (g : ℝ → ℝ) : Prop :=
  (∀ x, g x ≠ 0 → deriv g x = 0 → g x * deriv (deriv g) x < 0) ∨
  (∀ x, g x ≠ 0 → deriv g x = 0 → 0 < g x * deriv (deriv g) x)

theorem main : ∀ f : ℝ → ℝ,
    (BellShaped f ↔ ContDiff ℝ ∞ f ∧ Decays f ∧ (∀ x, f x ≠ 0) ∧
      ∀ n : ℕ, ∀ x, deriv (iteratedDeriv n f) x = 0 →
        iteratedDeriv n f x * deriv (deriv (iteratedDeriv n f)) x < 0) ∧
    (DerivativeInterlacing f ↔ ContDiff ℝ ∞ f ∧
      ∀ n : ℕ, SignTest (iteratedDeriv n f)) := by
  sorry

end OMA.S_mo_282596_c2
