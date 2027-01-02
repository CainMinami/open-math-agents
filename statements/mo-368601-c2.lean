-- corrects: mo-368601
import Mathlib

/-!
Interesting classes of topological spaces locally modelled on some fixed spaces, https://mathoverflow.net/questions/368601
Credit: @pankajarm
Background result on the class of spaces locally modelled on Cantor space `ℕ → Bool` ("Cantor manifolds"):
`main` proves `Cantor ≃ₜ Cantor × Cantor`, and that the class is closed under binary products and binary
disjoint sums (the charts are products, resp. images, of charts). Other local models (Hilbert manifolds,
orbifolds, Menger manifolds, spectral spaces) and any classification are not covered.
-/

namespace OMA.S_mo_368601_c2

/-- Cantor space. -/
abbrev Cantor := ℕ → Bool

/-- Every point has an open neighbourhood homeomorphic to Cantor space. -/
def CantorCharts (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Cantor)

theorem main : Nonempty (Cantor ≃ₜ Cantor × Cantor) ∧
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y], CantorCharts X → CantorCharts Y →
      CantorCharts (X × Y) ∧ CantorCharts (X ⊕ Y) := by
  sorry

end OMA.S_mo_368601_c2
