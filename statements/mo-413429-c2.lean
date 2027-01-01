-- corrects: mo-413429
import Mathlib

/-!
MathOverflow 413429 asks for other finite-group probability results whose
proofs extend to compact Hausdorff groups, and examples of obstacles.
We give one of each for the distribution of element orders. The classical
three-quarters bound for solutions of x² = 1 extends by translation invariance.
In contrast, the probabilistic formulation of Cauchy's theorem detects
prime-order elements in finite groups, but even an existing involution can
be invisible to Haar probability in a compact group.
-/

open MeasureTheory
namespace OMA.S_mo_413429_c2

theorem main :
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
      3 / 4 < μ.real {x : G | x ^ 2 = 1} →
        (∀ a b : G, a * b = b * a) ∧ (∀ a : G, a ^ 2 = 1)) ∧
    (∀ (G : Type) [Group G] [Fintype G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
      (p : ℕ) [Fact p.Prime],
      (p ∣ Fintype.card G ↔ 0 < μ {x : G | orderOf x = p}) ∧
      ((∃ x : G, orderOf x = p) ↔ 0 < μ {x : G | orderOf x = p})) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (μ : Measure G), μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧
      (∃ x : G, orderOf x = 2) ∧ μ {x : G | orderOf x = 2} = 0) := by sorry

end OMA.S_mo_413429_c2
