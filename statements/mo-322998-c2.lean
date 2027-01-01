-- corrects: mo-322998
import Mathlib

namespace OMA.S_mo_322998_c2

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G) (_ : LocallyCompactSpace G)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ρ : G →* (H →L[ℂ] H)ˣ),
      Continuous ρ ∧ Continuous (fun p : G × H => (ρ p.1).val p.2) ∧
      (∀ M : Submodule ℂ H, IsClosed (M : Set H) →
        (∀ g : G, ∀ x ∈ M, (ρ g).val x ∈ M) → M = ⊥ ∨ M = ⊤) ∧
      ∃ T : H →L[ℂ] H, (∀ g : G, Commute T (ρ g).val) ∧
        ∀ c : ℂ, T ≠ c • (1 : H →L[ℂ] H) := by sorry

end OMA.S_mo_322998_c2
