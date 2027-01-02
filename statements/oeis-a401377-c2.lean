-- corrects: oeis-a401377
import Mathlib.Init

/-!
Coprime prime divisors of a divisor sum, https://oeis.org/A401377
Credit: @pankajarm
Partial result on Antti Karttunen's conjecture for the adjacent primes 2 and 3.
For all exponents 6k+2 and 6l+2 the product is a square, and 7 and 13
both divide its divisor sum without dividing the square. We represent
the divisor sum by the standard product of the two geometric sums.
We do not derive that product formula or treat other prime pairs.
-/

namespace OMA.S_oeis_a401377_c2

def geom (b : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => 1 + b * geom b n

def prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

theorem main : ∀ k l : Nat,
    let a := 6*k+2
    let b := 6*l+2
    let n := 2^a * 3^b
    let s := geom 2 a * geom 3 b
    (∃ t : Nat, n = t^2) ∧ prime 7 ∧ prime 13 ∧
    7 ∣ s ∧ 13 ∣ s ∧ ¬7 ∣ n ∧ ¬13 ∣ n := by sorry

end OMA.S_oeis_a401377_c2
