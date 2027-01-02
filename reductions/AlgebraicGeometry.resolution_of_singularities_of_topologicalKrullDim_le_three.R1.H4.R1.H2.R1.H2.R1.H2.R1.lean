import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H4_R1_H2_R1_H2_R1

namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H4_R1_H2_R1_H2_R1_H2_R1

open CategoryTheory AlgebraicGeometry

/-- Surface resolution in characteristic 2 for normal separated finite-type integral surfaces (dim = 2). -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] [CharP k 2] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

/-- Surface resolution in characteristic 3 for normal separated finite-type integral surfaces (dim = 2). -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] [CharP k 3] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

/-- Surface resolution in prime characteristic p ≥ 5 for normal separated finite-type integral surfaces (dim = 2). -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], 5 ≤ p → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

theorem main : H1 → H2 → H3 →
    OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 k _ _ p _ _ X sX _ _ _ _ hdim hnorm
  have hp : p.Prime := Fact.out
  by_cases hp2 : p = 2
  · subst hp2
    exact h1 k sX hdim hnorm
  · by_cases hp3 : p = 3
    · subst hp3
      exact h2 k sX hdim hnorm
    · have hp2le : 2 ≤ p := hp.two_le
      have hp4 : p ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
      exact h3 k p sX (by omega) hdim hnorm

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H4_R1_H2_R1_H2_R1_H2_R1
