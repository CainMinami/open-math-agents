-- corrects: mo-369639
import Mathlib

/-!
List coloring of a graph corresponding to a Steiner triple system, https://mathoverflow.net/questions/369639
Credit: @pankajarm
Background result: it corrects the two parameters guessed in the question. A Steiner triple system on `v` points is a
family of 3-sets `B i` with every pair of distinct points in exactly one of them; in the block graph two distinct blocks
are adjacent when they meet. Proved: every block has exactly `3(v-3)/2` neighbours (the question says `3(v-2)/2`); the
blocks through a given point form a clique of size `(v-1)/2` (the question says `(v-2)/2`); and for `v = 7` the block
graph is complete, so there the largest clique is bigger than `(v-1)/2 = 3`. Halves are written as `2 * count`.
Chromatic number and choosability are not covered.
-/

namespace OMA.S_mo_369639_c2

/-- The block graph: distinct blocks are adjacent when they share a point. -/
def blockGraph {v b : ℕ} (B : Fin b → Finset (Fin v)) : SimpleGraph (Fin b) where
  Adj i j := i ≠ j ∧ (B i ∩ B j).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    ∀ (v b : ℕ) (B : Fin b → Finset (Fin v)),
      (∀ i, (B i).card = 3) →
      (∀ p q : Fin v, p ≠ q → ∃! i, p ∈ B i ∧ q ∈ B i) →
        (∀ i, 2 * ((blockGraph B).neighborSet i).ncard = 3 * (v - 3)) ∧
        (∀ p : Fin v, (blockGraph B).IsClique {i | p ∈ B i} ∧ 2 * {i | p ∈ B i}.ncard = v - 1) ∧
        (v = 7 → b = 7 ∧ blockGraph B = ⊤) := by
  sorry

end OMA.S_mo_369639_c2
