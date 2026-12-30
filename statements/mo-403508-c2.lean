-- corrects: mo-403508
import Mathlib
/-! # Koszul differential of the complex of exterior forms, with the trace on the complement
https://mathoverflow.net/questions/403508

The question asks how to derive the formula `c(v') = -∑ᵢ Tr(ad K^i) Kᵢ ∧ v'` of Kumar–Vergne
(Astérisque 215, 1993, Lemma 36) for the Koszul differential of a top form `v'` on the
complement `r = g/k` of a subalgebra `k`.

What was corrected (review issues #200791, #202533 and #315074): the question prints the trace of
`ad K` on the subalgebra `k`, and the previous edition `mo-403508` copied it, so the accepted
disproof refutes only that subscript (on the 2-dimensional affine algebra `ad_k = 0`,
`ad_r = 1`). Kumar–Vergne's paper prints `ad_r`, the trace of the map induced by `ad K` on
`r ≅ g/k`; that is the map `r ↦ (e ⁅a k, b r⁆).2` used on the left-hand side. This edition puts
the trace over `R` of exactly that map on the right-hand side; the left-hand side and every
hypothesis are unchanged.

Credit: corrected statement: @TataSatyaPratheek; the misprint was identified in review issue
#200791 (CydeWeys, with the check of the printed paper by Cameron-Lyons and jswiergo) and the
corrected coefficient was reported in #315074 (chalu72).
-/
namespace OMA.S_mo_403508_c2
/-- On one subalgebra input and a tuple from the complementary subalgebra,
only mixed brackets contribute to the scalar Koszul differential. The
wedge with the trace character evaluates to the trace of `ad` on the complement
times the top form. -/
theorem main : ∀ (G K R : Type) [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    [LieRing K] [LieAlgebra ℝ K] [FiniteDimensional ℝ K]
    [LieRing R] [LieAlgebra ℝ R] [FiniteDimensional ℝ R]
    (a : K →ₗ⁅ℝ⁆ G) (b : R →ₗ⁅ℝ⁆ G) (e : G ≃ₗ[ℝ] K × R),
    (∀ k, e (a k) = (k,0)) → (∀ r, e (b r) = (0,r)) →
    ∀ (n : ℕ), Module.finrank ℝ R = n → ∀ (v : R [⋀^Fin n]→ₗ[ℝ] ℝ) (k : K) (x : Fin n → R),
    -(∑ j, v (Function.update x j (e ⁅a k,b (x j)⁆).2)) =
      -(LinearMap.trace ℝ R ((LinearMap.snd ℝ K R).comp ((e : G →ₗ[ℝ] K × R).comp
        ((LieAlgebra.ad ℝ G (a k)).comp (b : R →ₗ[ℝ] G))))) * v x := by sorry
end OMA.S_mo_403508_c2
