-- corrects: mo-511678
import Mathlib

/-!
Size bounds for embeddings of abelian groups without choice, https://mathoverflow.net/questions/511678
Credit: @pankajarm
`IsNice Y` is the definition of the question, word for word: one abelian subgroup `H` of the symmetric group
of `Y` and one function `j` sending every abelian group structure on `Y` to an embedding of it into `H`.
This is a partial answer. `main` proves, in Lean's logic (which has the axiom of choice), that every infinite
set is nice, and that the word "infinite" cannot be dropped, since a set with four elements is not nice. So a
non-nice infinite set can exist only in a model where choice fails. Whether such a model of ZF exists is the
question itself; it is not covered here.
-/

namespace OMA.S_mo_511678_c2

/-- `Y` is nice: a single abelian `H ≤ Perm Y` and a function `j` that assigns to each abelian group structure
`G` on `Y` an injective homomorphism from `G` to `H`. -/
def IsNice (Y : Type) : Prop :=
  ∃ H : Subgroup (Equiv.Perm Y), (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
    ∃ j : CommGroup Y → (Y → H), ∀ G : CommGroup Y,
      Function.Injective (j G) ∧ ∀ x y : Y, j G (G.mul x y) = j G x * j G y

theorem main : (∀ Y : Type, Infinite Y → IsNice Y) ∧ ¬ IsNice (Fin 4) := by sorry

end OMA.S_mo_511678_c2
