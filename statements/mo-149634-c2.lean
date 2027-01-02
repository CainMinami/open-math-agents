-- corrects: mo-149634
import Mathlib

namespace OMA.S_mo_149634_c2

open MeasureTheory Set Topology
open scoped ENNReal

/-!
对给定的边缘测度，检验有限多项约束能否由有限多个带权点同时满足。
一般情形包括无限测度。对每个可测覆盖及阈值，预先指定有限项，
使覆盖的总质量超过阈值时，这些项的质量之和至少达到阈值。
Radon 概率情形可以改用紧集控制。若每个紧集在各映射下的逆像之交紧，
则所有 Radon 概率都能提升当且仅当每个点有共同原像，无须可测选择。
原题的四个映射对给定的 Radon 概率只需检验有限组边缘约束。
-/

abbrev Event (X : Type) [MeasurableSpace X] := {s : Set X // MeasurableSet s}

def Atomic {Y : Type} [MeasurableSpace Y] (ν : Measure Y) : Prop :=
  ∃ (D : Type) (_ : Finite D) (y : D → Y) (w : D → ℝ≥0∞),
    ν = Measure.sum (fun d => w d • Measure.dirac (y d))

def Matches {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : I → Y → X) (μ : Measure X) (F : Finset (Event X)) (ν : Measure Y) : Prop :=
  ∀ i, ∀ s ∈ F, ν (p i ⁻¹' s.val) = μ s.val

abbrev Test (Y : Type) [MeasurableSpace Y] := (ℕ → Event Y) × ℝ≥0∞

def CoverTests {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (p : I → Y → X) (μ : Measure X) : Prop :=
  ∃ b : Test Y → Finset ℕ, ∀ (F : Finset (Event X)) (T : Finset (Test Y)),
    ∃ ν : Measure Y, Atomic ν ∧ Matches p μ F ν ∧
      ∀ t ∈ T, ν (⋃ n, (t.1 n).val) ≤ t.2 ∨ t.2 ≤ ∑ n ∈ b t, ν (t.1 n).val

abbrev Level := {r : ℝ≥0∞ // r < 1}

def TightTests {I X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y]
    (p : I → Y → X) (μ : Measure X) : Prop :=
  ∃ K : Level → Set Y, (∀ r, IsCompact (K r)) ∧
    ∀ (F : Finset (Event X)) (T : Finset Level),
      ∃ ν : Measure Y, Atomic ν ∧ IsProbabilityMeasure ν ∧ Matches p μ F ν ∧
        ∀ r ∈ T, r.val ≤ ν (K r)

def fourMaps (G : Type) [Group G] (i : Bool × Bool) (t : G × G × G) : G × G :=
  (if i.1 then t.2.2 else t.1, if i.2 then t.1 * t.2.1 * t.2.2⁻¹ else t.2.1)

def GroupCriterion (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  letI : MeasurableSpace (G × G) := borel _
  letI : MeasurableSpace (G × G × G) := borel _
  ∀ μ : Measure (G × G), IsProbabilityMeasure μ → μ.InnerRegular →
    ((∃ ν : Measure (G × G × G), IsProbabilityMeasure ν ∧
        ∀ i, ν.map (fourMaps G i) = μ) ↔
      ∀ F : Finset (Event (G × G)), ∃ ν : Measure (G × G × G),
        Atomic ν ∧ IsProbabilityMeasure ν ∧ Matches (fourMaps G) μ F ν) ∧
    ((∃ ν : Measure (G × G × G), IsProbabilityMeasure ν ∧
        ∀ i, ν.map (fourMaps G i) = μ) →
      ∃ ν : Measure (G × G × G), IsProbabilityMeasure ν ∧ ν.InnerRegular ∧
        ∀ i, ν.map (fourMaps G i) = μ)

theorem main :
    (∀ (I X Y : Type) [Finite I] [TopologicalSpace X] [TopologicalSpace Y]
      [LocallyCompactSpace X] [LocallyCompactSpace Y] [MeasurableSpace X] [BorelSpace X]
      [MeasurableSpace Y] [BorelSpace Y] (p : I → Y → X),
      (∀ i, IsQuotientMap (p i)) → ∀ μ : Measure X,
        (∃ ν : Measure Y, ∀ i, ν.map (p i) = μ) ↔ CoverTests p μ) ∧
    (∀ (I X Y : Type) [Finite I] [TopologicalSpace X] [TopologicalSpace Y]
      [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
      (p : I → Y → X), (∀ i, IsQuotientMap (p i)) →
      ∀ μ : Measure X, IsProbabilityMeasure μ → μ.InnerRegular →
        ((∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧
          ∀ i, ν.map (p i) = μ) ↔ TightTests p μ)) ∧
    (∀ (I X Y : Type) [Finite I] [Nonempty I] [TopologicalSpace X] [TopologicalSpace Y]
      [LocallyCompactSpace X] [LocallyCompactSpace Y] [T2Space X] [T2Space Y]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
      (p : I → Y → X), (∀ i, IsQuotientMap (p i)) →
      (∀ K : Set X, IsCompact K → IsCompact (⋂ i, p i ⁻¹' K)) →
      ((∀ μ : Measure X, IsProbabilityMeasure μ → μ.InnerRegular →
        ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ ν.InnerRegular ∧
          ∀ i, ν.map (p i) = μ) ↔ ∀ x : X, ∃ y : Y, ∀ i, p i y = x)) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [T2Space G] [IsTopologicalGroup G], GroupCriterion G) := by
  sorry

end OMA.S_mo_149634_c2
