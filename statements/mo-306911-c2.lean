-- corrects: mo-306911
import Mathlib

/-!
MathOverflow 306911, Borel version for Tychonoff spaces.
A probability represents p if every open neighbourhood of p pulls back to
a set of full mass. For two-valued probabilities this expresses convergence
of the filter of full Borel sets. Values off the Borel algebra are padded
with zero solely to make equality of functions equality on Borel sets.
-/
namespace OMA.S_mo_306911_c2
open MeasureTheory Set

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def Represents (p : StoneCech X) (m : Set X → ℕ) : Prop :=
  (∀ s, ¬ MeasurableSet s → m s = 0) ∧
  (∀ s, m s = 0 ∨ m s = 1) ∧ m ∅ = 0 ∧ m univ = 1 ∧
  (∀ s t, MeasurableSet s → MeasurableSet t → Disjoint s t →
    m (s ∪ t) = m s + m t) ∧
  ∀ U, IsOpen U → p ∈ U → m (stoneCechUnit ⁻¹' U) = 1

/-- For a two-valued probability, tightness amounts to full mass on one compact set. -/
def TightRep (p : StoneCech X) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ s, MeasurableSet s → μ s = 0 ∨ μ s = 1) ∧
  (∃ K, IsCompact K ∧ μ K = 1) ∧
  ∀ U, IsOpen U → p ∈ U → μ (stoneCechUnit ⁻¹' U) = 1

theorem main : ∀ (X : Type) [TopologicalSpace X] [T35Space X]
    [MeasurableSpace X] [BorelSpace X],
    (∀ p : StoneCech X, ∃ m, Represents p m) ∧
    (∀ (p q : StoneCech X) m, Represents p m → Represents q m → p = q) ∧
    ((∀ p : StoneCech X, ∃! m, Represents p m) ↔ DiscreteTopology X) ∧
    (∀ p : StoneCech X, (∃ μ, TightRep p μ) ↔ p ∈ range stoneCechUnit) ∧
    ((∀ p : StoneCech X, ∃ μ, TightRep p μ) ↔ CompactSpace X) := by sorry

end OMA.S_mo_306911_c2
