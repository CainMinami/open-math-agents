-- corrects: mo-428034
import Mathlib

/-!
# Higman's theorem: cyclic Higman relations have no nontrivial finite quotients

Source: https://mathoverflow.net/questions/428034
Credit: @Kay0k1, @yhay81

The parent statement `mo-428034` only proved that the 4-generator Higman relations
`a_i a_{i+1} a_i⁻¹ = a_{i+1}^2` vanish in groups of nilpotency class at most 2 (a 6-line
commutator check).

This corrected edition states Higman's theorem in full generality for all `n ≥ 1` and all
finite groups `G`: any family `a : ZMod n → G` satisfying the cyclic Higman relations
`a i * a (i + 1) * (a i)⁻¹ = a (i + 1) ^ 2` for all `i : ZMod n` must be trivial
(`∀ i, a i = 1`). In particular, the Higman group has no nontrivial finite quotients
(and hence trivial abelianization).

Not covered: manifold constructions and smoothability of homology spheres.
-/

namespace OMA.S_mo_428034_c2

theorem main :
    ∀ {G : Type} [Group G] [Finite G] (n : ℕ) [NeZero n] (a : ZMod n → G),
      (∀ i : ZMod n, a i * a (i + 1) * (a i)⁻¹ = a (i + 1) ^ 2) →
      ∀ i : ZMod n, a i = 1 := by
  sorry

end OMA.S_mo_428034_c2
