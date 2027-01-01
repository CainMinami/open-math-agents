-- corrects: mo-390035
import Mathlib

/-!
For a local multiplication chart, the two left Haar measures give ambient
left Haar measure up to normalization exactly when the modular characters
agree on the second factor near the identity. This includes the two factors
NA and K in the Iwasawa example. No normality is required.
-/

namespace OMA.S_mo_390035_c2
open MeasureTheory MeasureTheory.Measure Set Topology Filter
open scoped ENNReal

theorem main : ∀ {H K G : Type} [Group H] [Group K] [Group G]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace G]
    [IsTopologicalGroup H] [IsTopologicalGroup K] [IsTopologicalGroup G]
    [T2Space H] [T2Space K] [T2Space G]
    [LocallyCompactSpace H] [LocallyCompactSpace K] [LocallyCompactSpace G]
    [SecondCountableTopology H] [SecondCountableTopology K] [SecondCountableTopology G]
    [MeasurableSpace H] [MeasurableSpace K] [MeasurableSpace G]
    [BorelSpace H] [BorelSpace K] [BorelSpace G]
    (ν : Measure H) (η : Measure K) (γ : Measure G)
    [ν.IsHaarMeasure] [η.IsHaarMeasure] [γ.IsHaarMeasure]
    (i : H →* G) (j : K →* G), Continuous i → Continuous j →
    ∀ e : OpenPartialHomeomorph (H × K) G, 1 ∈ e.source →
    (∀ x ∈ e.source, e x = i x.1 * j x.2) →
    ((∃ V : Set (H × K), IsOpen V ∧ 1 ∈ V ∧ V ⊆ e.source ∧
      ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ A ⊆ V, MeasurableSet A →
        γ (e '' A) = c * (ν.prod η) A) ↔
      ∀ᶠ k in 𝓝 (1 : K), modularCharacter (j k) = modularCharacter k) := by sorry

end OMA.S_mo_390035_c2
