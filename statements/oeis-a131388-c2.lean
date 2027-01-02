-- corrects: oeis-a131388
import Mathlib.Init

/-!
Well-definedness and injectivity of Kimberling's Rule 1, https://oeis.org/A131388
Credit: @pankajarm
Partial answer to Clark Kimberling's permutation conjecture for all seeds,
including A131388 with seed (1,0). The parent copied the printed lower
bound 1-x < h and thus incorrectly excluded downward moves to position 1.
Here -x < h allows every positive target, as in Program 2. There is a
unique infinite run. Positions and displacements never repeat, and every
position after the seed is positive. Surjectivity remains open here.
Step zero represents the first term.
-/

namespace OMA.S_oeis_a131388_c2

structure State where
  x : Int
  d : Int
  positions : List Int
  deltas : List Int

def fresh (s : State) (h : Int) :=
  h ∉ s.deltas ∧ s.x + h ∉ s.positions

def down (s : State) (h : Int) := -s.x < h ∧ h < 0 ∧ fresh s h

def up (s : State) (h : Int) := 0 < h ∧ fresh s h

def chosen (s : State) (h : Int) : Prop :=
  (down s h ∧ ∀ k, down s k → k ≤ h) ∨
  ((¬ ∃ k, down s k) ∧ up s h ∧ ∀ k, up s k → h ≤ k)

def advance (s : State) (h : Int) : State :=
  ⟨s.x+h,h,(s.x+h)::s.positions,h::s.deltas⟩

def follows (a : Nat) (d : Int) (u : Nat → State) : Prop :=
  u 0 = ⟨a,d,[a],[d]⟩ ∧ ∀ n, ∃ h, chosen (u n) h ∧ u (n+1) = advance (u n) h

theorem main : ∀ (a : Nat) (d : Int), ∃ u, follows a d u ∧
    (∀ v, follows a d v → v = u) ∧
    (∀ n, 0 < (u (n+1)).x) ∧
    ∀ i j, i < j → (u i).x ≠ (u j).x ∧ (u i).d ≠ (u j).d := by sorry

end OMA.S_oeis_a131388_c2
