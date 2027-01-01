-- corrects: mo-269430
import Mathlib

/-!
# Increasing trees with sibling pairs

On a nonempty odd subset of the ordered labels, number the vertices in increasing
order starting at zero. Vertex zero is the root. Vertices 1 and 2 are siblings,
as are 3 and 4, and so on. Each pair has one common parent of smaller rank.
The parent table stores the rank of that parent once per pair. Following parents
strictly decreases rank, so every vertex reaches the root.
-/

namespace OMA.S_mo_269430_c2

abbrev OddLabels (n : ℕ) := {s : Finset (Fin n) // Odd s.card}

abbrev SiblingTree (n : ℕ) :=
  Σ s : OddLabels n, (i : Fin (s.val.card / 2)) → Fin (2 * i.val + 1)

theorem main :
    ∀ n : ℕ, Nat.card (SiblingTree n) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose (2 * k + 1) * ((2 * k).factorial / (2 ^ k * k.factorial)) := by
  sorry

end OMA.S_mo_269430_c2
