-- corrects: mo-447450
import Mathlib

/-!
Centralizers and algebraic groups: the exact centralizer chain length of `GL₂(k)`
Source: https://mathoverflow.net/questions/447450
Credit: @pankajarm; the length convention (a chain `G₀ > G₁ > ⋯ > Gₘ` has length `m`) is from
YCor's comment.

`k` is any field and the group is `GL (Fin 2) k`, the points `GL₂(k)`. A chain of centralizers of
length `m` is given by sets `S 0, …, S m` whose centralizers `Subgroup.centralizer (S i)` strictly
decrease. `main` proves that every such chain has length `m ≤ 2`, and that length `2` is attained
(`GL₂(k) > C(u) > Z` with `u` a unipotent element), so the centralizer chain length of `GL₂(k)` is
exactly `2`, well below the bound `n² = 4` from linear equations. This is a partial answer: it
settles `n = 2` over the `k`-points; simple groups and `GL_n` for `n ≥ 3` are not covered. The
earlier statement records the bound `n²` for `GL_n` that the question calls easy; the question
asks for better bounds than those from a faithful representation.
-/

namespace OMA.S_mo_447450_c2

theorem main : ∀ (k : Type) [Field k],
    (∀ (m : ℕ) (S : Fin (m + 1) → Set (GL (Fin 2) k)),
      StrictAnti (fun i => Subgroup.centralizer (S i)) → m ≤ 2) ∧
    ∃ S : Fin 3 → Set (GL (Fin 2) k), StrictAnti (fun i => Subgroup.centralizer (S i)) := by
  sorry

end OMA.S_mo_447450_c2
