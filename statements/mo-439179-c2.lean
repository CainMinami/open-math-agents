-- corrects: mo-439179
import Mathlib

/-!
MathOverflow 439179, Ali Taghavi. The infimum is pointwise in the extended
nonnegative reals, with empty infimum infinity. Repeated balls can be
discarded since all costs are nonnegative. The criteria below use only
ordinary constant powers of diameters. The pointwise infimum is upper
semicontinuous, so continuity requires control of its lower limits.
-/

open Set Metric
open scoped ENNReal

namespace OMA.S_mo_439179_c2

variable {X : Type} [MetricSpace X]

abbrev Disc (X : Type) := X × {r : ℝ // 0 < r}

def region (i : Disc X) := ball i.1 i.2.val

def NullCost (s : Set X) (f : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : Finset (Disc X),
    (∀ x ∈ s, ∃ i ∈ D, x ∈ region i) ∧
    ∀ t : Disc X → X, (∀ i ∈ D, t i ∈ region i) →
      ∑ i ∈ D, diam (region i) ^ f (t i) ≤ ε

noncomputable def dimension (x : X) : ℝ≥0∞ :=
  ⨅ (f : X → ℝ) (_ : Continuous f ∧ (∀ y, 0 < f y) ∧ NullCost univ f),
    ENNReal.ofReal (f x)

def Small (s : Set X) (a : ℝ) := NullCost s (fun _ => a)

/-- Union of all open sets with arbitrarily cheap covers at exponent a. -/
def thin (X : Type) [MetricSpace X] (a : ℝ) : Set X :=
  {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Small U a}

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X],
    (¬ (∃ a : ℝ, 0 < a ∧ Small (univ : Set X) a) →
      ∀ x : X, dimension x = ∞) ∧
    ((∃ a : ℝ, 0 < a ∧ Small (univ : Set X) a) →
      (Continuous (dimension : X → ℝ≥0∞) ↔
        ∀ a b : ℝ, 0 < a → a < b → closure (thin X a) ⊆ thin X b) ∧
      ((∃ c : ℝ≥0∞, ∀ x : X, dimension x = c) ↔
        ∀ a b : ℝ, 0 < a → a < b → (thin X a).Nonempty → Small (univ : Set X) b) ∧
      ((∀ x : X, dimension x = dimH (univ : Set X)) ↔
        (∀ a : ℝ, 0 < a → ENNReal.ofReal a < dimH (univ : Set X) → thin X a = ∅) ∧
        (∀ a : ℝ, dimH (univ : Set X) < ENNReal.ofReal a → Small (univ : Set X) a))) := by
  sorry

end OMA.S_mo_439179_c2
