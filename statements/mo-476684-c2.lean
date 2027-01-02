-- corrects: mo-476684
import Mathlib

/-!
Stone–Weierstrass for topological fields, https://mathoverflow.net/questions/476684

The example must be both nonmetrizable and outside Type V. The second assertion
gives a test for arbitrary Hausdorff topological fields using compact graphs in
one fixed power of the field. Only the last coordinate needs to be approximated
by polynomials in the other coordinates. The index set allows countably many
coordinates for each neighbourhood of zero.
-/

namespace OMA.S_mo_476684_c2

open Set Topology

/-- Subalgebras over F already contain all constant functions. On a compact
domain the compact-open topology is the topology of uniform convergence. -/
def StoneWeierstrass (F : Type) [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : Subalgebra F C(X, F)), A.SeparatesPoints → Dense (A : Set C(X, F))

/-- The small-product condition defining a topology of type V. -/
def TypeV (F : Type) [Field F] [TopologicalSpace F] : Prop :=
  ∀ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 (0 : F), ∀ x y : F, x * y ∈ V → x ∈ U ∨ y ∈ U

abbrev Index (F : Type) := Set F × ℕ

/-- The graph test involves only subsets of a fixed product of copies of F. -/
def CompactGraphTest (F : Type) [Field F] [TopologicalSpace F]
    [IsTopologicalDivisionRing F] : Prop :=
  ∀ K : Set ((Index F → F) × F), IsCompact K →
    InjOn Prod.fst K →
    let coord : Index F → C(↥K, F) := fun i =>
      ⟨fun z => z.val.1 i, (continuous_apply i).comp continuous_subtype_val.fst⟩
    (⟨fun z => z.val.2, continuous_subtype_val.snd⟩ : C(↥K, F)) ∈
      closure (↑(Algebra.adjoin F (range coord)) : Set C(↥K, F))

theorem main :
    (∃ (F : Type) (_ : Field F) (_ : TopologicalSpace F) (_ : IsTopologicalDivisionRing F),
      T2Space F ∧ ¬ TopologicalSpace.MetrizableSpace F ∧ ¬ TypeV F ∧ StoneWeierstrass F) ∧
    (∀ (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F] [T2Space F],
      StoneWeierstrass F ↔ CompactGraphTest F) := by
  sorry

end OMA.S_mo_476684_c2
