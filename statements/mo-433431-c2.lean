-- corrects: mo-433431
import Mathlib

/-!
Künneth theorem in a simple context, https://mathoverflow.net/questions/433431
Credit: @pankajarm
The algebraic step of the proposed Mayer–Vietoris / five-lemma induction: tensoring an exact sequence with a
fixed module `Q` (playing `H^i(X)`). `main` proves: exactness is preserved when `Q` is a vector space over a
field, and when `Q` is a free `ℤ`-module (exactness and injectivity); but for `Q = ℤ/2` the injective map
`2· : ℤ → ℤ` becomes non-injective after `ℤ/2 ⊗ -`, so `ℤ/2` is not flat over `ℤ` (the asker's worry).
Background result: cohomology, Mayer–Vietoris, the Künneth formula and the spectral sequence from the
comments are not formalized.
-/

namespace OMA.S_mo_433431_c2

open TensorProduct

theorem main :
    (∀ (K : Type) [Field K] (Q M N P : Type) [AddCommGroup Q] [Module K Q] [AddCommGroup M] [Module K M]
      [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P] (f : M →ₗ[K] N) (g : N →ₗ[K] P),
      Function.Exact f g → Function.Exact (f.lTensor Q) (g.lTensor Q)) ∧
    (∀ (Q M N P : Type) [AddCommGroup Q] [Module.Free ℤ Q] [AddCommGroup M] [AddCommGroup N]
      [AddCommGroup P] (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P),
      (Function.Exact f g → Function.Exact (f.lTensor Q) (g.lTensor Q)) ∧
      (Function.Injective f → Function.Injective (f.lTensor Q))) ∧
    Function.Injective (2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ) ∧
    ¬ Function.Injective ((2 • LinearMap.id : ℤ →ₗ[ℤ] ℤ).lTensor (ZMod 2)) ∧
    ¬ Module.Flat ℤ (ZMod 2) := by sorry

end OMA.S_mo_433431_c2
