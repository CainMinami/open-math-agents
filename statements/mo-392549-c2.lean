-- corrects: mo-392549
import Mathlib

/-!
Zariski dense K-points for any non-trivial finite Galois extension K/ℚ, https://mathoverflow.net/questions/392549
Credit: @pankajarm
Background result, from a comment by R. van Dobben de Bruyn: if a `ℚ`-scheme `V` has a `K`-point for every non-trivial
finite Galois extension `K/ℚ`, then `V` has a `ℚ_p`-point for every prime `p` and an `ℝ`-point. Only the existence of
`K`-points is assumed, not their density. We also prove the fact behind it: for every `p` some quadratic Galois
extension of `ℚ` embeds in both `ℚ_p` and `ℝ`. Whether `V` must have a `ℚ`-point, which the same commenter calls
likely a very hard question, is left open.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_392549_c2

/-- The `ℚ`-scheme `w : V ⟶ Spec ℚ` has an `F`-point: a morphism `Spec F ⟶ V` over `Spec ℚ`. -/
def HasPoint {V : Scheme.{0}} (w : V ⟶ Spec (.of ℚ)) (F : Type) [Field F] [Algebra ℚ F] : Prop :=
  ∃ f : Spec (.of F) ⟶ V, f ≫ w = Spec.map (CommRingCat.ofHom (algebraMap ℚ F))

theorem main :
    (∀ (V : Scheme.{0}) (w : V ⟶ Spec (.of ℚ)),
      (∀ (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K],
        ¬ Function.Bijective (algebraMap ℚ K) → HasPoint w K) →
      (∀ (p : ℕ) [Fact p.Prime], HasPoint w ℚ_[p]) ∧ HasPoint w ℝ) ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
      Module.finrank ℚ K = 2 ∧ IsGalois ℚ K ∧ Nonempty (K →ₐ[ℚ] ℚ_[p]) ∧ Nonempty (K →ₐ[ℚ] ℝ)) := by
  sorry

end OMA.S_mo_392549_c2
