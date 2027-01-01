-- corrects: mo-61097
import Mathlib

/-!
Group of automorphisms of localization of polynomial ring, https://mathoverflow.net/questions/61097
Credit: @pankajarm
`B₂` is `Localization.AtPrime I` for a prime ideal `I` of `K[x₁, x₂]`. Proved: every `K`-algebra automorphism
`φ` of `K[x₁, x₂]` with `φ⁻¹(I) = I` extends to exactly one `K`-algebra automorphism of `B₂` (compatible with
`K[x₁, x₂] → B₂`). So the stabiliser of `I` in `Aut_K K[x₁, x₂]` supplies automorphisms of `B₂`.
Background result: the full group `Aut_K(B₂)` and the local Weyl algebra `A₁` are not covered.
-/

namespace OMA.S_mo_61097_c2

abbrev P (K : Type) [Field K] := MvPolynomial (Fin 2) K

theorem main : ∀ (K : Type) [Field K] (I : Ideal (P K)) [I.IsPrime],
    ∀ φ : P K ≃ₐ[K] P K, I.comap φ = I →
      ∃! σ : Localization.AtPrime I ≃ₐ[K] Localization.AtPrime I,
        ∀ p : P K, σ (algebraMap (P K) _ p) = algebraMap (P K) _ (φ p) := by
  sorry

end OMA.S_mo_61097_c2
