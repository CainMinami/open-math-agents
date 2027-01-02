-- corrects: mo-511601
import Mathlib

/-!
Is this graph-coloring principle provable without choice?, https://mathoverflow.net/questions/511601
Credit: @pankajarm
`Valid E red` is the asker's principle AltC for the digraph `E` (`E u v` means `u → v`): some
vertex is red and every red vertex has a blue successor with a red successor. `main` proves two
things about it: well-foundedness of `E` rules out `→`-cycles; and once a successor-selecting
function `s` (with `E v (s v)`) and a start vertex are given, the explicit coloring
`red v ↔ v = s^[2k] v₀ for some k` is valid in any cycle-free leafless digraph, so the asker's
proof of AltC needs choice only to pick the path, nothing else.
Background result: Lean's logic includes choice, so this cannot and does not settle the question,
whether AltC is provable in ZF; the permutation models, the asymmetric-quotient theorem and
Theorem 2 of the question are not covered.
-/

namespace OMA.S_mo_511601_c2

/-- The coloring with red set `red` is valid for the graph `E` (`E u v` means `u → v`). -/
def Valid {V : Type} (E : V → V → Prop) (red : V → Prop) : Prop :=
  (∃ v, red v) ∧ ∀ v, red v → ∃ w, E v w ∧ ¬ red w ∧ ∃ x, E w x ∧ red x

theorem main : ∀ (V : Type) (E : V → V → Prop),
    (WellFounded E → ∀ v : V, ¬ Relation.TransGen E v v) ∧
    (∀ (s : V → V) (v₀ : V), (∀ v, E v (s v)) → (∀ v : V, ¬ Relation.TransGen E v v) →
      Valid E (fun v => ∃ k : ℕ, v = s^[2 * k] v₀)) := by sorry

end OMA.S_mo_511601_c2
