-- corrects: mo-110295
import Mathlib

/-!
MathOverflow 110295 asks what a space of filters of algebraic sets can do.
Use the whole lattice of Zariski closed sets, with no finiteness or least-member
condition. Testing single equations gives a continuous retraction onto the
ordinary spectrum. Its section picks out exactly the principal filters.
The infinite product example shows why restricting to these loses information.
-/
namespace OMA.S_mo_110295_c2
open PrimeSpectrum

/-- Prime filters on the lattice of closed subsets of a space. -/
structure ClosedPrime (X : Type) [TopologicalSpace X] where
  sets : Set (Set X)
  closed : ∀ Z ∈ sets, IsClosed Z
  univ_mem : Set.univ ∈ sets
  empty_not_mem : ∅ ∉ sets
  upward : ∀ {Z W}, Z ∈ sets → IsClosed W → Z ⊆ W → W ∈ sets
  inter_mem : ∀ {Z W}, Z ∈ sets → W ∈ sets → Z ∩ W ∈ sets
  prime : ∀ {Z W}, IsClosed Z → IsClosed W → Z ∪ W ∈ sets → Z ∈ sets ∨ W ∈ sets

instance (X : Type) [TopologicalSpace X] : TopologicalSpace (ClosedPrime X) :=
  TopologicalSpace.generateFrom {U | ∃ Z : Set X, IsClosed Z ∧ U = {F | Z ∉ F.sets}}

def Principal {X : Type} [TopologicalSpace X] (F : ClosedPrime X) : Prop :=
  ∃ Z ∈ F.sets, ∀ W ∈ F.sets, Z ⊆ W

theorem main :
    (∀ (R : Type) [CommRing R],
      ∃ (i : PrimeSpectrum R → ClosedPrime (PrimeSpectrum R))
        (r : ClosedPrime (PrimeSpectrum R) → PrimeSpectrum R),
        Continuous i ∧ Continuous r ∧ Function.LeftInverse r i ∧
        (∀ p Z, Z ∈ (i p).sets ↔ IsClosed Z ∧ p ∈ Z) ∧
        (∀ F f, f ∈ (r F).asIdeal ↔ zeroLocus ({f} : Set R) ∈ F.sets) ∧
        (∀ F, i (r F) = F ↔ Principal F)) ∧
    (∃ F : ClosedPrime (PrimeSpectrum (ℕ → ℚ)), ¬ Principal F) := by
  sorry

end OMA.S_mo_110295_c2
