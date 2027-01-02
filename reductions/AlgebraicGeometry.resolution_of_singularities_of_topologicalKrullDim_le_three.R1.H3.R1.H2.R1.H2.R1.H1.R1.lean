import OMAReductions.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H2_R1

/-
Split resolution of singularities for normal separated finite-type integral surfaces (dim = 2)
in prime characteristic p over a perfect field k by the prime characteristic:
- H1: p = 2;
- H2: p = 3;
- H3: 5 ≤ p.
-/

namespace OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H2_R1_H1_R1

open AlgebraicGeometry

/-- Surface resolution for normal separated finite-type integral surfaces in characteristic 2. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], p = 2 → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

/-- Surface resolution for normal separated finite-type integral surfaces in characteristic 3. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], p = 3 → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

/-- Surface resolution for normal separated finite-type integral surfaces in prime characteristic ≥ 5. -/
def H3 : Prop :=
  ∀ (k : Type) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [QuasiCompact sX]
    [IsSeparated sX], 5 ≤ p → topologicalKrullDim X = 2 →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) → Scheme.HasResolution sX

theorem main : H1 → H2 → H3 →
    OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 k _ _ p hp _ X sX _ _ _ _ hX hnorm
  have hge2 : 2 ≤ p := hp.out.two_le
  by_cases h2p : p = 2
  · exact h1 k p sX h2p hX hnorm
  · by_cases h3p : p = 3
    · exact h2 k p sX h3p hX hnorm
    · have hne4 : p ≠ 4 := by
        rintro rfl
        have hpr : Nat.Prime 4 := hp.out
        norm_num at hpr
      exact h3 k p sX (by omega) hX hnorm

end OMA.R_AlgebraicGeometry_resolution_of_singularities_of_topologicalKrullDim_le_three_R1_H3_R1_H2_R1_H2_R1_H1_R1
