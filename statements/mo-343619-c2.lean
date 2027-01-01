-- corrects: mo-343619
import Mathlib

/-!
# Integer circuit membership with arithmetic gates

https://mathoverflow.net/questions/343619

Following Emil Jeřábek's clarification, the instance supplies a finite set
at every input. Each wire carries a set. Even two references to the same
wire take the full Cartesian product at a binary gate.
-/

namespace OMA.S_mo_343619_c2

/-- A pair (a,b) codes a − b. Every integer has such a code. -/
abbrev ZCode := ℕ × ℕ

def value (z : ZCode) : ℤ := (z.1 : ℤ) - z.2

def inputsOf (xs : List ZCode) : Set ℤ := {z | ∃ x ∈ xs, value x = z}

/-- Two operation bits followed by two wire indices. -/
abbrev Gate := (Bool × Bool) × ℕ × ℕ

def operation (op : Bool × Bool) (x y : ℤ) : ℤ :=
  bif op.1 then x * y else bif op.2 then x - y else x + y

/-- Gates are in topological order. Wire zero is the newest wire.
An out-of-range reference denotes the empty set. -/
def step (w : List (Set ℤ)) (g : Gate) : List (Set ℤ) :=
  Set.image2 (operation g.1) (w.getD g.2.1 ∅) (w.getD g.2.2 ∅) :: w

/-- Finite input lists, gates and an output wire index. -/
abbrev Circuit := List (List ZCode) × List Gate × ℕ

def output (c : Circuit) : Set ℤ :=
  (c.2.1.foldl step (c.1.map inputsOf)).getD c.2.2 ∅

/-- Membership is uniformly decidable, including the proposed zero query. -/
theorem main : PrimrecRel (fun (c : Circuit) (z : ZCode) => value z ∈ output c) := by sorry

end OMA.S_mo_343619_c2
