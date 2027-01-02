import OMAStatements.S_mo_159600_c2
import Mathlib

namespace W3eTiles

open OMA.S_mo_159600_c2

def tab : Fin 4 → Fin 4 → Fin 4 → ℕ :=
  ![![![0, 2, 8, 4], ![10, 15, 12, 6], ![3, 11, 14, 7], ![1, 9, 13, 5]],
    ![![0, 2, 8, 4], ![10, 15, 12, 6], ![3, 11, 14, 7], ![9, 13, 5, 1]],
    ![![0, 2, 8, 4], ![10, 15, 14, 6], ![3, 1, 11, 7], ![9, 12, 13, 5]],
    ![![0, 2, 8, 4], ![10, 15, 14, 6], ![3, 11, 13, 7], ![1, 9, 12, 5]]]

def sol (k : Fin 4) : Cell 4 → Fin 4 → Bool := fun p d => Nat.testBit (tab k p.1 p.2) d.val

theorem sol_inj : Function.Injective sol := by decide

theorem sol_ok : ∀ k, IsSolution (sol k) := by
  unfold IsSolution
  decide

end W3eTiles

open OMA.S_mo_159600_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_159600_c2.main := by
  classical
  unfold solutionCount
  let f : Fin 4 → { b : Cell 4 → Fin 4 → Bool // IsSolution b } :=
    fun k => ⟨W3eTiles.sol k, W3eTiles.sol_ok k⟩
  have hf : Function.Injective f := by
    intro a b h
    exact W3eTiles.sol_inj (congrArg Subtype.val h)
  have := Fintype.card_le_of_injective f hf
  simpa using this
