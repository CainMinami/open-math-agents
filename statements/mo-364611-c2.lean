-- corrects: mo-364611
import Mathlib

/-!
MathOverflow 364611. Nonemptiness of the quotient also forces nonemptiness
of the source. The proposed existence statement has a negative answer.
-/
namespace OMA.S_mo_364611_c2
open Topology

theorem main : ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (q : X → Y),
    Nonempty Y ∧ SecondCountableTopology X ∧ LocallyCompactSpace X ∧ T2Space X ∧
    Topology.IsQuotientMap q ∧ FrechetUrysohnSpace Y ∧ T35Space Y ∧
    ∀ y : Y, ¬ (𝓝 y).IsCountablyGenerated := by sorry

end OMA.S_mo_364611_c2
