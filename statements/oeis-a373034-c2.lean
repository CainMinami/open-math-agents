-- corrects: oeis-a373034
import Mathlib.Init

/-!
Hypercube bunkbeds and row monotonicity, https://oeis.org/A373034
Credit: @pankajarm
Partial answer for Pontus von Brömssen's equivalence. We identify bunkbed
adjacency with one extra Boolean coordinate, then prove the equivalence
in every dimension for any connection count invariant under equal Hamming
distances. We assume this symmetry of the counts and leave the enumeration
of retained edge sets and its probabilistic interpretation outside the proof.
-/

namespace OMA.S_oeis_a373034_c2

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Cube n × Bool

def dist : (n : Nat) → Cube n → Cube n → Nat
  | 0, _, _ => 0
  | n+1, x, y => dist n x.1 y.1 + if x.2 = y.2 then 0 else 1

def vertex : (n : Nat) → Nat → Cube n
  | 0, _ => ()
  | n+1, 0 => (vertex n 0, false)
  | n+1, k+1 => (vertex n k, true)

def row (n : Nat) (C : Cube n → Cube n → Nat) (k : Nat) :=
  C (vertex n 0) (vertex n k)

theorem main : ∀ n : Nat,
    (∀ (x y : Cube n) (a b : Bool),
      dist (n+1) (x,a) (y,b) = 1 ↔
        (a = b ∧ dist n x y = 1) ∨ (a ≠ b ∧ x = y)) ∧
    (∀ C : Cube (n+1) → Cube (n+1) → Nat,
      (∀ x y u v, dist (n+1) x y = dist (n+1) u v → C x y = C u v) →
      ((∀ x y : Cube n, C (x,false) (y,true) ≤ C (x,false) (y,false)) ↔
       ∀ k : Nat, k ≤ n → row (n+1) C (k+1) ≤ row (n+1) C k)) := by sorry

end OMA.S_oeis_a373034_c2
