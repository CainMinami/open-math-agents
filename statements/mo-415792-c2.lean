-- corrects: mo-415792
import Mathlib

/-!
Power law correction factor in tree enumeration via naïve division, https://mathoverflow.net/questions/415792
Credit: @pankajarm
Background result, the exact form of David E Speyer's comment that the gap between the true count and the
naive count is the automorphism group size. For trees on the vertex set `Fin n`:
`∑_{labelled trees T} |Aut T| = n! · (number of unlabelled trees)` (isomorphism classes), so
the number of unlabelled trees is the naive count `#labelled / n!` times the average `|Aut T|`, and at least
the naive count. The asymptotics (Otter's `C α^n n^(-5/2)`, Cayley's formula) and the reason the exponents
`-5/2` agree are not covered.
-/

namespace OMA.S_mo_415792_c2
open scoped Classical

/-- Labelled trees on `Fin n`. -/
abbrev LTree (n : ℕ) := {T : SimpleGraph (Fin n) // T.IsTree}

/-- Two labelled trees are equivalent when they are isomorphic graphs. -/
def isoSetoid (n : ℕ) : Setoid (LTree n) where
  r T T' := Nonempty (T.1 ≃g T'.1)
  iseqv := ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨f.comp e⟩⟩

theorem main : ∀ n : ℕ,
    ∑ T : LTree n, Nat.card (T.1 ≃g T.1) = n.factorial * Nat.card (Quotient (isoSetoid n)) ∧
    Nat.card (LTree n) ≤ n.factorial * Nat.card (Quotient (isoSetoid n)) := by
  sorry

end OMA.S_mo_415792_c2
