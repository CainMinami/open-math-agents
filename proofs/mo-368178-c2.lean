import OMAStatements.S_mo_368178_c2

open OMA.S_mo_368178_c2

namespace PathExample

-- The path runs through 3, 1, 0, 2, 4 in that order.
def edge (i j : Fin 5) : Prop :=
  (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 4)

def path : SimpleGraph (Fin 5) where
  Adj i j := edge i j ∨ edge j i
  symm := by constructor; intro i j h; exact Or.symm h
  loopless := by constructor; unfold edge; decide

instance : DecidableRel path.Adj := fun i j => by
  change Decidable (edge i j ∨ edge j i)
  unfold edge
  infer_instance

def middleFirst := Equiv.refl (Fin 5)
def sidesFirst : Equiv.Perm (Fin 5) := (Equiv.swap 0 1).trans (Equiv.swap 0 2)

theorem choices : greedy path middleFirst ∧ greedy path sidesFirst := by
  unfold greedy
  decide +kernel

theorem middle : profile path middleFirst = ![2, 1, 1, 0, 0] := by
  funext i
  fin_cases i <;> decide +kernel

theorem sides : profile path sidesFirst = ![2, 2, 0, 0, 0] := by
  funext i
  fin_cases i <;> decide +kernel

end PathExample

open PathExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368178_c2.main) := by
  intro h
  have bad := h 5 path middleFirst choices.1 sidesFirst
  rw [middle, sides] at bad
  revert bad
  unfold majorizes
  decide +kernel
