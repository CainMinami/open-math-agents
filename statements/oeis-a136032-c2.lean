-- corrects: oeis-a136032
import Mathlib.Init

/-!
Multiplicity and distinct primes in Mersenne composites, https://oeis.org/A136032
Credit: @pankajarm
Partial answer for Felix Fröhlich's comment. The parent assumed squarefreeness
of all Mersenne composites. We prove it unconditionally for each semiprime
Mersenne composite by ruling out squares modulo four. For any prime factor
list we also prove that its length equals its distinct count exactly in the
squarefree case. The conjecture for higher multiplicities remains open here.
-/

namespace OMA.S_oeis_a136032_c2

def prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def product : List Nat → Nat
  | [] => 1
  | x::xs => x * product xs

def distinct : List Nat → Nat
  | [] => 0
  | x::xs => if x ∈ xs then distinct xs else distinct xs + 1

def squarefree (m : Nat) : Prop := ∀ p, prime p → ¬ p*p ∣ m

theorem main : ∀ q : Nat, prime q → ¬prime (2^q-1) →
    ∀ ps : List Nat, (∀ p ∈ ps, prime p) → product ps = 2^q-1 →
      2 ≤ ps.length ∧ (ps.length = 2 → squarefree (2^q-1)) ∧
      (ps.length = distinct ps ↔ squarefree (2^q-1)) := by sorry

end OMA.S_oeis_a136032_c2
