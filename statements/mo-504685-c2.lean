-- corrects: mo-504685
import Mathlib

/-!
Solving sparse polynomial systems over F₂, MathOverflow 504685.

A front end for SAT with native arbitrary-arity even parity constraints.
Each monomial occurrence gets a wire numbered by equation and term.
Tseitin clauses define the AND wires. The parity rows never expand into CNF.
Size counts one unit per constraint plus every literal or parity input.
The reduction preserves individual solutions, including the nonzero requirement.
-/
namespace OMA.S_mo_504685_c2

abbrev Bit := ZMod 2
abbrev Mon (n : Nat) := List (Fin n)
abbrev Poly (n : Nat) := List (Mon n)
abbrev Wire := Nat × Nat
abbrev Var (n : Nat) := Fin n ⊕ Wire
abbrev Lit (n : Nat) := Var n × Bit

variable {n : Nat}

def Good (s : List (Poly n)) (x : Fin n → Bit) : Prop :=
  x ≠ 0 ∧ ∀ p ∈ s, (p.map fun m => (m.map x).prod).sum = 0

inductive Constraint (n : Nat) where
  | clause (ls : List (Lit n))
  | even (ws : List Wire)

def Holds (x : Fin n → Bit) (y : Wire → Bit) : Constraint n → Prop
  | .clause ls => ∃ l ∈ ls, Sum.elim x y l.1 = l.2
  | .even ws => (ws.map y).sum = 0

def Sat (x : Fin n → Bit) (y : Wire → Bit) (cs : List (Constraint n)) : Prop :=
  ∀ c ∈ cs, Holds x y c

def cost : Constraint n → Nat
  | .clause ls => 1 + ls.length
  | .even ws => 1 + ws.length

def size (cs : List (Constraint n)) := (cs.map cost).sum

def gate (w : Wire) (m : Mon n) : List (Constraint n) :=
  .clause ((.inr w, 1) :: m.map (fun i => (.inl i, 0))) ::
    m.map (fun i => .clause [(.inr w, 0), (.inl i, 1)])

def row (i : Nat) (p : Poly n) : List (Constraint n) :=
  .even (p.zipIdx.map fun t => (i, t.2)) ::
    p.zipIdx.flatMap (fun t => gate (i, t.2) t.1)

def encode (s : List (Poly n)) : List (Constraint n) :=
  .clause ((List.finRange n).map fun i => (.inl i, 1)) ::
    s.zipIdx.flatMap (fun t => row t.2 t.1)

def inputSize (s : List (Poly n)) : Nat :=
  1 + n + (s.map fun p => 1 + (p.map fun m => 1 + m.length).sum).sum

theorem main : ∀ n (s : List (Poly n)),
    size (encode s) ≤ 4 * inputSize s ∧
    ∀ x : Fin n → Bit, Good s x ↔ ∃ y, Sat x y (encode s) := by sorry

end OMA.S_mo_504685_c2
