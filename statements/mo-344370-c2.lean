-- corrects: mo-344370
import Mathlib

/-!
# Boolean functional equations
https://mathoverflow.net/questions/344370

For one unknown n-ary Boolean function, compile finite systems of identities
(including nested calls) into Boolean algebra on its truth-table bits.
The resulting formula contains no function calls. Its satisfying assignments
are exactly the solutions. Constants, XOR and AND suffice for all Boolean gates.

For the displayed family there is also a direct parametrization. Take any
mask m (the example uses false,true,true). Choose a bit p flipped by m.
Assign arbitrary values on the face x p = false and copy along mask pairs.
The face values are unique. With the zero mask every table works.
-/

namespace OMA.S_mo_344370_c2

abbrev Cube (n : ℕ) := Fin n → Bool

inductive Term (n : ℕ) where
  | lit (b : Bool)
  | input (i : Fin n)
  | add (a b : Term n)
  | mul (a b : Term n)
  | call (args : Fin n → Term n)

def eval {n : ℕ} (f : Cube n → Bool) (x : Cube n) : Term n → Bool
  | .lit b => b
  | .input i => x i
  | .add a b => xor (eval f x a) (eval f x b)
  | .mul a b => eval f x a && eval f x b
  | .call args => f (fun i => eval f x (args i))

inductive Formula (n : ℕ) where
  | lit (b : Bool)
  | bit (y : Cube n)
  | add (a b : Formula n)
  | mul (a b : Formula n)
  | allBits (a : Fin n → Formula n)
  | anyRow (a : Cube n → Formula n)

def value {n : ℕ} (t : Cube n → Bool) : Formula n → Bool
  | .lit b => b
  | .bit y => t y
  | .add a b => xor (value t a) (value t b)
  | .mul a b => value t a && value t b
  | .allBits a => decide (∀ i, value t (a i) = true)
  | .anyRow a => decide (∃ y, value t (a y) = true)

def same {n : ℕ} (a b : Formula n) : Formula n :=
  .add (.lit true) (.add a b)

def expand {n : ℕ} (x : Cube n) : Term n → Formula n
  | .lit b => .lit b
  | .input i => .lit (x i)
  | .add a b => .add (expand x a) (expand x b)
  | .mul a b => .mul (expand x a) (expand x b)
  | .call args => .anyRow fun y =>
      .mul (.bit y) (.allBits fun i => same (expand x (args i)) (.lit (y i)))

def constraints {n : ℕ} : List (Term n × Term n) → Formula n
  | [] => .lit true
  | (a,b) :: es => .mul (constraints es)
      (.add (.lit true) (.anyRow fun x => .add (expand x a) (expand x b)))

def shift {n : ℕ} (m x : Cube n) (b : Bool) : Cube n :=
  fun i => xor (x i) (m i && b)

def repFace {n : ℕ} (m : Cube n) (p : Fin n) (hp : m p = true) (x : Cube n) :
    {y : Cube n // y p = false} :=
  ⟨shift m x (x p), by simp [shift, hp]⟩

theorem main :
    (∀ (n : ℕ) (es : List (Term n × Term n)) (f : Cube n → Bool),
      value f (constraints es) = true ↔
        ∀ e ∈ es, ∀ x, eval f x e.1 = eval f x e.2) ∧
    (∀ (n : ℕ) (m : Cube n) (f : Cube n → Bool),
      (∀ x, f x = f (shift m x (f x))) ↔
        ∀ (p : Fin n) (hp : m p = true),
          ∃! g : {y : Cube n // y p = false} → Bool,
            ∀ x, f x = g (repFace m p hp x)) := by sorry

end OMA.S_mo_344370_c2
