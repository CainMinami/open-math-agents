-- corrects: mo-62
import Mathlib

/-!
Points of a weakly locally separated algebraic space, https://mathoverflow.net/questions/62
Credit: @pankajarm
Background result: the Galois-theoretic step of David Rydh's answer. For a Galois extension `K/k₀` (Rydh
passes to the perfect closure of `k₀` and takes `K` algebraically closed), every locally closed subgroup `H`
of `Gal(K/k₀)` with the Krull topology is closed and is the Galois group of exactly one intermediate field,
namely its fixed field. In the answer `H = R(K)`, so the relation is cut out by an intermediate field.
Algebraic spaces, the immersion `j`, descent, and the question itself (also when `K/k₀` is not algebraic)
are not covered.
-/

namespace OMA.S_mo_62_c2

theorem main :
    ∀ (k₀ K : Type) [Field k₀] [Field K] [Algebra k₀ K] [IsGalois k₀ K] (H : Subgroup (K ≃ₐ[k₀] K)),
      IsLocallyClosed (H : Set (K ≃ₐ[k₀] K)) →
      IsClosed (H : Set (K ≃ₐ[k₀] K)) ∧
      (IntermediateField.fixedField H).fixingSubgroup = H ∧
      ∃! L : IntermediateField k₀ K, L.fixingSubgroup = H := by
  sorry

end OMA.S_mo_62_c2
