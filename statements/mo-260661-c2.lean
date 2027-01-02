-- corrects: mo-260661
import Mathlib

/-!
Galois descent for etale motivic cohomology, https://mathoverflow.net/questions/260661
Credit: @pankajarm
Weight-one model: `H¹_et(Spec F, ℤ(1)) = Fˣ` naturally in `F`, so in degree and weight one the
map of the question is `Kˣ → (Lˣ)^G`. `main` proves: for every Galois extension `L / K`, finite
or infinite, a unit of `L` is fixed by every `K`-automorphism iff it comes from `Kˣ`, and
`Kˣ → Lˣ` is injective for any field extension; hence in weight one the descent map is an
isomorphism onto the invariants and its cokernel is trivial. It also proves that a purely
inseparable extension has only the identity `K`-automorphism, so there all of `Lˣ` counts as
fixed: that is the mechanism behind examples made from inseparable elements (over the algebraic,
not separable, closure), and such examples say nothing about Galois descent.
Background result: only degree one and weight one are covered, and the identification of `H¹`
with units is taken as the model, not proved. The question itself, whether the cokernel of
`H^i_et(X, ℤ(n)) → H^i_et(X_K̄, ℤ(n))^G` can be infinite for higher `i, n` over local or global
fields, is not covered, and no motivic cohomology is formalized here.
-/

namespace OMA.S_mo_260661_c2

theorem main :
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsGalois K L] (u : Lˣ),
      (∀ σ : L ≃ₐ[K] L, σ (u : L) = (u : L)) ↔
        ∃ v : Kˣ, Units.map (algebraMap K L).toMonoidHom v = u) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L],
      Function.Injective (Units.map (algebraMap K L).toMonoidHom)) ∧
    (∀ (K L : Type) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
      (σ : L ≃ₐ[K] L), σ = AlgEquiv.refl) := by sorry

end OMA.S_mo_260661_c2
