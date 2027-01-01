-- corrects: mo-85227
import Mathlib

/-!
Jordan's Theorem on primitive permutation groups, https://mathoverflow.net/questions/85227
Credit: @pankajarm
Partial answer: if `G ≤ Sym(α)` is primitive on `n = |α|` points and contains a `p`-cycle
(`p` prime, `p < n`), then `G` is `(n - p + 1)`-transitive (Jordan, Wielandt 13.2). For
`n = p + 2` this is Derek Holt's remark that `G` is 3-transitive. Whether such `G` must be
`A_n`, `S_n`, `SL(2,2^q)` or `ΣL(2,2^q)` without CFSG is not covered.
-/

namespace OMA.S_mo_85227_c2

open MulAction

theorem main : ∀ (α : Type) [Fintype α] [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (p : ℕ),
    p.Prime → IsPreprimitive G α → ∀ g ∈ G, g.IsCycle → g.support.card = p →
      p < Fintype.card α → IsMultiplyPretransitive G α (Fintype.card α - p + 1) := by sorry

end OMA.S_mo_85227_c2
