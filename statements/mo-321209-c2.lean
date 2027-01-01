-- corrects: mo-321209
import Mathlib

/-!
# Eight invariants in the adjoint tensor cube

Hauke Reddmann, https://mathoverflow.net/questions/321209

We ask the final existence question over ℂ, explicitly excluding nilpotent Lie
algebras. The proposed counts in lower degrees are heuristic motivation in
the question. The dimension here counts all tensors fixed by the diagonal
Lie action on the third tensor power of the adjoint representation.
-/

open scoped TensorProduct

namespace OMA.S_mo_321209_c2

theorem main :
    ∃ (L : Type) (lieRing : LieRing L),
      letI : LieRing L := lieRing
      ∃ lieAlgebra : LieAlgebra ℂ L,
        letI : LieAlgebra ℂ L := lieAlgebra
        Module.Finite ℂ L ∧ ¬ LieAlgebra.IsSemisimple ℂ L ∧
          ¬ LieRing.IsNilpotent L ∧
          Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ L (L ⊗[ℂ] (L ⊗[ℂ] L))) = 8 := by
  sorry

end OMA.S_mo_321209_c2
