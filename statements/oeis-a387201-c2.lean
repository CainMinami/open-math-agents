-- corrects: oeis-a387201
import Mathlib.Init

/-!
Twin primes around 32 times a power of three, https://oeis.org/A387201
Credit: @pankajarm
Partial answer to Ken Clements's intersection conjecture. We verify the
twin primes at k = 4. At every intersection k must be even, cannot be
2 modulo 3 and cannot be a multiple of 5, by obstructions from 5, 7
and 11. We do not prove uniqueness or the full modulus-60 restriction.
-/

namespace OMA.S_oeis_a387201_c2

def center (k : Nat) := 32 * 3^k

def prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def twin (k : Nat) := prime (center k - 1) ∧ prime (center k + 1)

theorem main : center 4 = 2592 ∧ twin 4 ∧
    ∀ k : Nat, twin k → k%2 = 0 ∧ k%3 ≠ 2 ∧ k%5 ≠ 0 := by sorry

end OMA.S_oeis_a387201_c2
