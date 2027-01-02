-- corrects: oeis-a354749
import Mathlib.Init

/-!
A repeated term in the greedy coprime sequence, https://oeis.org/A354749
Credit: @pankajarm
Counterexample to the permutation conjecture in Scott R. Shannon's entry.
Following the parent's finite search, we prove that its upper endpoint
itself is admissible for any positive current term and any finite history.
We compute the first six terms with indices starting at one. In particular
the second and sixth terms coincide. Surjectivity remains open here.
-/

namespace OMA.S_oeis_a354749_c2

def eligible (x : Nat) (P : List Nat) (y : Nat) :=
  1 < y ∧ Nat.Coprime y x ∧ y*x ∉ P

def bound (x : Nat) (P : List Nat) := 1 + x * (P.sum+1)

def pick (x : Nat) (P : List Nat) :=
  ((List.range (bound x P + 1)).find? (fun y =>
    decide (1 < y ∧ Nat.Coprime y x ∧ y*x ∉ P))).getD 0

def state : Nat → Nat × List Nat
  | 0 => (1, [])
  | n+1 =>
    let (x,P) := state n
    let y := pick x P
    (y,y*x :: P)

def term (n : Nat) := (state (n-1)).1

theorem main :
    (∀ (x : Nat) (P : List Nat), 0 < x → eligible x P (bound x P)) ∧
    ([1,2,3,4,5,6].map term = [1,2,3,4,5,2]) ∧
    ¬(∀ i j : Nat, 0 < i → 0 < j → term i = term j → i = j) := by sorry

end OMA.S_oeis_a354749_c2
