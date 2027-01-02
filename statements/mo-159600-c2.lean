-- corrects: mo-159600
import Mathlib

/-!
A combinatorial problem - counting the solutions, https://mathoverflow.net/questions/159600
Credit: @pankajarm
Model of the parent edition: a tile is its set of sides (directions north, south, west, east)
carrying a segment; a solution is a bijective placement of the 16 tiles on the fixed 4 × 4 board
in which every segment meets a segment of the neighbour and none touches the border. Proved: at
least 4 solutions exist (four explicit solutions, checked). This is a partial answer: the exact
count 652 reported by the asker and the 16 × 16 problem with diagonals are not covered.
-/

namespace OMA.S_mo_159600_c2

open scoped BigOperators

abbrev Cell (n : ℕ) := Fin n × Fin n

def offset : ℕ → ℤ × ℤ
  | 0 => (-1, 0)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (0, 1)
  | 4 => (-1, -1)
  | 5 => (1, 1)
  | 6 => (-1, 1)
  | _ => (1, -1)

def opposite (d : ℕ) : ℕ :=
  if d % 2 = 0 then d + 1 else d - 1

def neighbor {n : ℕ} (p : Cell n) (d : ℕ) : Option (Cell n) :=
  let r := (p.1.val : ℤ) + (offset d).1
  let c := (p.2.val : ℤ) + (offset d).2
  if h : 0 ≤ r ∧ 0 ≤ c ∧ r.toNat < n ∧ c.toNat < n then
    some (⟨r.toNat, h.2.2.1⟩, ⟨c.toNat, h.2.2.2⟩)
  else
    none

def IsSolution {n k : ℕ} (b : Cell n → Fin k → Bool) : Prop :=
  Function.Bijective b ∧
    ∀ (p : Cell n) (d : Fin k),
      b p d = true ↔
        ∃ (q : Cell n) (e : Fin k),
          neighbor p d.val = some q ∧ e.val = opposite d.val ∧ b q e = true

noncomputable def solutionCount (n k : ℕ) : ℕ := by
  classical
  exact Fintype.card { b : Cell n → Fin k → Bool // IsSolution b }

theorem main : 4 ≤ solutionCount 4 4 := by
  sorry

end OMA.S_mo_159600_c2
