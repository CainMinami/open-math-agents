import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Split normal proper integral surface resolution in prime characteristic `p`
over a perfect field `k : Type` into the three standard Lipman regimes:
* `H1`: `p = 2`
* `H2`: `p = 3`
* `H3`: `5 ≤ p`
-/

namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H1_R1_H1_R1

open CategoryTheory AlgebraicGeometry

/-- Surface resolution in characteristic 2 for normal proper integral surfaces (dim = 2). -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] [IsProper sX], p = 2 → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

/-- Surface resolution in characteristic 3 for normal proper integral surfaces (dim = 2). -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] [IsProper sX], p = 3 → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

/-- Surface resolution in characteristic p ≥ 5 for normal proper integral surfaces (dim = 2). -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX] [IsProper sX], 5 ≤ p → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

theorem main : H1 → H2 → H3 →
    OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 k _ _ p hp _ X sX _ _ _ _ _ hdim hnorm
  by_cases hp2 : p = 2
  · exact h1 k p sX hp2 hdim hnorm
  · by_cases hp3 : p = 3
    · exact h2 k p sX hp3 hdim hnorm
    · have hp5 : 5 ≤ p := by
        have hprime : Nat.Prime p := hp.out
        have hge2 : 2 ≤ p := hprime.two_le
        have hne4 : p ≠ 4 := by
          rintro rfl
          norm_num at hprime
        omega
      exact h3 k p sX hp5 hdim hnorm

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H1_R1_H1_R1
