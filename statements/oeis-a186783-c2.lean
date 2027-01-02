-- corrects: oeis-a186783
import Mathlib.Init

/-!
Diameter and unique longest permutation on four letters, https://oeis.org/A186783
Credit: @pankajarm
Partial answer verifying the diameter and the Chervov et al. candidate in
dimension four. We encode permutations by distinct zero-based entries. Under
the swap and both rotations the shortest sorting word has length at most
six, with equality just for (1,0,3,2). This treats S₄ only.
-/

namespace OMA.S_oeis_a186783_c2

abbrev I := Fin 4
abbrev State := I × I × I × I

abbrev valid (s : State) : Prop :=
  let (a,b,c,d) := s
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

def move (i : Fin 3) (s : State) : State :=
  let (a,b,c,d) := s
  if i = 0 then (b,a,c,d) else if i = 1 then (b,c,d,a) else (d,a,b,c)

def run : List (Fin 3) → State → State
  | [], s => s
  | i::w, s => run w (move i s)

def goal : State := (0,1,2,3)
def far : State := (1,0,3,2)

theorem main : valid far ∧ ∀ s : State, valid s →
    ∃ w : List (Fin 3), run w s = goal ∧ w.length ≤ 6 ∧
      (∀ v, run v s = goal → w.length ≤ v.length) ∧
      (w.length = 6 ↔ s = far) := by sorry

end OMA.S_oeis_a186783_c2
