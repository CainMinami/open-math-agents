-- corrects: mo-348209
import Mathlib

/-!
# Characterisation of algebras with Euler trivial modules

Mare's question at https://mathoverflow.net/questions/348209 asks whether, for
an algebra of finite global dimension, every indecomposable module is Euler
trivial if and only if every indecomposable module has vanishing positive
self-Ext.

We use the finite-dimensional representation setting over a field. The parent
statement required finite-dimensional modules but allowed an infinite-dimensional
algebra. Here the algebra is finite-dimensional over the same field. In this
setting the Ext spaces and endomorphism spaces of finite-dimensional modules
are finite-dimensional, so no extra eligibility conditions are needed on them.
The projective dimension bound applies to all modules and truncates the Euler
sum after degree `n`. The degree-zero term is the dimension of the endomorphism
space.
-/

open CategoryTheory CategoryTheory.Abelian
open scoped ModuleCat.Algebra

namespace OMA.S_mo_348209_c2

theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
      (n : ℕ), (∀ M : ModuleCat.{0} A, projectiveDimension M ≤ n) →
        ((∀ M : ModuleCat.{0} A, FiniteDimensional k M → Indecomposable M →
            ∀ i : ℕ, 0 < i → Subsingleton (Ext M M i)) ↔
          (∀ M : ModuleCat.{0} A, FiniteDimensional k M → Indecomposable M →
            (∑ i ∈ Finset.range (n + 1),
              (-1 : ℤ) ^ i * (Module.finrank k (Ext M M i) : ℤ)) =
                (Module.finrank k (M ⟶ M) : ℤ))) := by
  sorry

end OMA.S_mo_348209_c2
