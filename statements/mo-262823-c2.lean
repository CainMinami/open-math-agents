-- corrects: mo-262823
import Mathlib

/-!
MathOverflow 262823, yhay81. A Minkowski unit in a totally real cyclic field.
Index the conjugates by the group itself, i.e. by successive powers of any
generator. Its action shifts these generators cyclically. The sole relation
is the full orbit product, so deleting one conjugate gives a basis for a
finite-index subgroup modulo torsion (by Dirichlet's rank formula).
-/
open NumberField

namespace OMA.S_mo_262823_c2

theorem main : ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K]
    [IsGalois ℚ K] [IsCyclic (K ≃ₐ[ℚ] K)],
    ∃ u : (𝓞 K)ˣ, ∀ a : (K ≃ₐ[ℚ] K) → ℤ,
      (∏ g, (g (u : K)) ^ a g) = 1 ↔ ∃ c : ℤ, ∀ g, a g = c := by sorry

end OMA.S_mo_262823_c2
