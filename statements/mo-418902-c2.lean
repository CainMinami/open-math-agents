-- corrects: mo-418902
import Mathlib

namespace OMA.S_mo_418902_c2

/-! For strongly continuous unitary representations of σ-compact groups
(in particular countable discrete or second countable locally compact groups),
every nonzero vector generates a proper algebraic subrepresentation in infinite
dimension. Under topological irreducibility this subrepresentation is dense.
The orbit span is precisely what finite linear combinations of group operators
produce on the vector, before completing the operator algebra.
See https://mathoverflow.net/questions/418902 and the comments by Ruy, Narutaka Ozawa and Benjamin Steinberg. -/

def invariant {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* H ≃ₗᵢ[ℂ] H) (W : Submodule ℂ H) : Prop :=
  ∀ g x, x ∈ W → ρ g x ∈ W

theorem main : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (_ : ¬ FiniteDimensional ℂ H) (ρ : G →* H ≃ₗᵢ[ℂ] H),
    (∀ x, Continuous fun g => ρ g x) →
    ∀ x : H, x ≠ 0 →
    let W := Submodule.span ℂ (Set.range fun g => ρ g x)
    invariant ρ W ∧ W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ((∀ U : Submodule ℂ H, IsClosed (U : Set H) → invariant ρ U → U = ⊥ ∨ U = ⊤) →
        Dense (W : Set H)) := by
  sorry

end OMA.S_mo_418902_c2
