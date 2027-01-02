-- corrects: mo-429871
import Mathlib

/-!
Robust (=error-correcting) configurations in Conway's Game of Life,
https://mathoverflow.net/questions/429871
Credit: @pankajarm
The post observes "at least 2-robust configurations exist, since the all-dead one is such". `main`
shows that observation is sharp: on ℤ × ℤ, with `step` the B3/S23 rule on finite configurations and
`Robust k C` the post's own definition (every `C'` at Hamming distance ≤ k from `C` agrees with `C`
on every finite box from some time on), the empty configuration is 2-robust but NOT 3-robust — the
blinker `{(0,0),(1,0),(2,0)}`, at distance 3, has period 2 and keeps the cell `(1,0)` alive forever.
`main` also checks that `step` is the B3/S23 rule (membership in `step C` is exactly Conway's
condition), so the robustness claims are about the real rule.
Not covered: the question itself (whether k-robust configurations exist for every k, and how to build
them) and the torus setting.
-/

namespace OMA.S_mo_429871_c2

/-- The 3 × 3 block around `x` (`x` itself and its eight neighbours). -/
def nbhd (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(x.1 - 1, x.2 - 1), (x.1 - 1, x.2), (x.1 - 1, x.2 + 1), (x.1, x.2 - 1), x, (x.1, x.2 + 1),
    (x.1 + 1, x.2 - 1), (x.1 + 1, x.2), (x.1 + 1, x.2 + 1)}

/-- The number of live neighbours of `x` in the configuration `C`. -/
def liveNeighbours (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ) : ℕ :=
  (C.filter (fun y => y ≠ x ∧ |y.1 - x.1| ≤ 1 ∧ |y.2 - x.2| ≤ 1)).card

/-- One step of Conway's rule B3/S23. -/
def step (C : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (C.biUnion nbhd).filter fun x =>
    (if x ∈ C then liveNeighbours C x = 2 ∨ liveNeighbours C x = 3
      else liveNeighbours C x = 3)

/-- The post's notion: `C` is `k`-robust when every configuration at Hamming distance at most `k`
from `C` agrees with `C` on every finite box from some time on. -/
def Robust (k : ℕ) (C : Finset (ℤ × ℤ)) : Prop :=
  ∀ C' : Finset (ℤ × ℤ), ((C \ C') ∪ (C' \ C)).card ≤ k →
    ∀ B : Finset (ℤ × ℤ), ∃ N : ℕ, ∀ i ≥ N, step^[i] C' ∩ B = step^[i] C ∩ B

/-- The blinker: three live cells in a row. -/
def blinker : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0)}

theorem main :
    (∀ (C : Finset (ℤ × ℤ)) (x : ℤ × ℤ), x ∈ step C ↔
        ((x ∈ C ∧ (liveNeighbours C x = 2 ∨ liveNeighbours C x = 3)) ∨
          (x ∉ C ∧ liveNeighbours C x = 3)))
    ∧ Robust 2 ∅
    ∧ step (step blinker) = blinker
    ∧ (∀ i : ℕ, (1, 0) ∈ step^[i] blinker)
    ∧ ¬ Robust 3 ∅ := by sorry

end OMA.S_mo_429871_c2
