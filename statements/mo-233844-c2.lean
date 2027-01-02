-- corrects: mo-233844
import Mathlib

/-!
How to construct large sets of m-dimensional vectors over a finite field such that any m of them are
independent?, https://mathoverflow.net/questions/233844
Credit: @pankajarm
Settles the case `m = 2` over every finite field `F` with `q` elements: the maximum number of vectors in `F²`
any two of which are linearly independent is `q + 1`. The family `(0,1)` and `(1,a)` for `a ∈ F` (indexed by
`Option F`, `q + 1` members) works, and every such family has at most `q + 1` members (distinct points of
the projective line). This is a partial answer: `m ≥ 3` (MDS codes, the MDS conjecture) is not covered.
-/

namespace OMA.S_mo_233844_c2

theorem main : ∀ (F : Type) [Field F] [Fintype F],
    (∃ v : Option F → (Fin 2 → F), ∀ i j, i ≠ j → LinearIndependent F ![v i, v j]) ∧
    (∀ (ι : Type) [Fintype ι] (v : ι → (Fin 2 → F)),
      (∀ i j, i ≠ j → LinearIndependent F ![v i, v j]) → Fintype.card ι ≤ Fintype.card F + 1) := by
  sorry

end OMA.S_mo_233844_c2
