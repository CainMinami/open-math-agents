-- corrects: oeis-a389638
import Mathlib.Init

/-!
Four squares of primes, https://oeis.org/A389638
Credit: @pankajarm
For Peter Luschny's A389638 we verify a finite membership algorithm.
It tests divisors below each candidate prime, lists square sums of
two primes up to a common bound and looks for a complementary pair.
We also prove that every term is 8 or is congruent to 1 or 2 modulo 4.
-/

namespace OMA.S_oeis_a389638_c2

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def primeTest (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all (fun d => decide (d ∣ p → d = 1))

def squares (n : Nat) : List Nat :=
  let ps := (List.range (n+1)).filter primeTest
  ps.flatMap (fun p => ps.map (fun q => p^2 + q^2))

def member (k : Nat) : Bool :=
  let s := squares (2*k)
  s.any (fun x => s.any (fun y => decide (x+y = 2*k)))

def represented (k : Nat) := ∃ p q r s : Nat, prime p ∧ prime q ∧
  prime r ∧ prime s ∧ p^2 + q^2 + r^2 + s^2 = 2*k

theorem main :
    (∀ k : Nat, member k = true ↔ represented k) ∧
    (∀ k : Nat, represented k → k = 8 ∨ k%4 = 1 ∨ k%4 = 2) := by sorry

end OMA.S_oeis_a389638_c2
