-- corrects: mo-204401
import Mathlib

/-!
What is the complexity of intersecting two matrix algebras over a finite field?,
https://mathoverflow.net/questions/204401
Credit: @pankajarm
Background result: correctness of the asker's linear-algebra procedure. For any field `F`, `n` and set `S` of
`n × n` matrices, the span of `Alg(S)` (`Algebra.adjoin F S`) is the least subspace `V` with `1 ∈ V` and
`a * v ∈ V` for all `a ∈ S`, `v ∈ V` (so the echelon loop may stop once `V` is stable under the generators);
and the intersection of the two algebras is the intersection of their spans as subspaces. The question's
complexity question (is there a faster method) is not covered.
-/

namespace OMA.S_mo_204401_c2

theorem main : ∀ (F : Type) [Field F] (n : ℕ) (S T : Set (Matrix (Fin n) (Fin n) F)),
    IsLeast {V : Submodule F (Matrix (Fin n) (Fin n) F) |
        (1 : Matrix (Fin n) (Fin n) F) ∈ V ∧ ∀ a ∈ S, ∀ v ∈ V, a * v ∈ V}
      (Subalgebra.toSubmodule (Algebra.adjoin F S)) ∧
    Subalgebra.toSubmodule (Algebra.adjoin F S ⊓ Algebra.adjoin F T) =
      Subalgebra.toSubmodule (Algebra.adjoin F S) ⊓ Subalgebra.toSubmodule (Algebra.adjoin F T) := by
  sorry

end OMA.S_mo_204401_c2
