-- corrects: mo-175940
import Mathlib

/-!
# Classification of rank-1 torsion-free modules by the Hilbert scheme of points

Source: https://mathoverflow.net/questions/175940#comment440530_175940
Credit: @yhay81

The follow-up comment asks whether the union of the Hilbert schemes of zero-dimensional
subschemes classifies isomorphism classes of torsion-free sheaves on a general smooth affine
variety, or whether additional relations must be divided out.

The parent statement `mo-175940` allowed `R = k` (0-dimensional `Spec k`) and arbitrary-rank
modules `M`; the parent proof refuted it using `R = k` and the rank-2 module `k × k`, which
cannot be isomorphic to any ideal of `k` by dimension alone.

`main` states the corrected claim restricted to positive-dimensional smooth affine integral
varieties (`¬ Module.Finite k R`) and rank-1 finitely generated torsion-free modules
(`Module.rank R M = 1`), asserting that every such `M` is isomorphic to an ideal `I` of finite
colength and that distinct finite-colength ideals are non-isomorphic as `R`-modules.
Not covered: the main post's broader question about automorphism groups of modules and general
moduli descriptions.
-/

namespace OMA.S_mo_175940_c2

universe u

theorem main :
    ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
      [Algebra.Smooth k R],
      ¬ Module.Finite k R →
      (∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
        [Module.IsTorsionFree R M],
        Module.rank R M = 1 →
        ∃ I : Ideal R, Module.Finite k (R ⧸ I) ∧ Nonempty (M ≃ₗ[R] I)) ∧
      (∀ I J : Ideal R, Module.Finite k (R ⧸ I) → Module.Finite k (R ⧸ J) →
        Nonempty (I ≃ₗ[R] J) → I = J) := by
  sorry

end OMA.S_mo_175940_c2
