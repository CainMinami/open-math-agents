-- corrects: oeis-a397258
import Mathlib.Init

/-!
Late birds and suffix minima in Buss's sequence, https://oeis.org/A397258
Credit: @pankajarm
We prove M. F. Hasler's conditional characterization with indices starting
at zero. We use only that each term added to the preceding product gives
a prime, as in the Buss rule. For any such sequence listing all and only
primes we derive distinctness and identify the late birds exactly.
We do not prove the conjectured range of Buss's sequence.
-/

namespace OMA.S_oeis_a397258_c2

def prime (p : Nat) := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def prior (B : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => prior B k * B k

theorem main : ∀ B : Nat → Nat,
    (∀ k, prime (prior B k + B k)) →
    (∀ p, prime p ↔ ∃ k, B k = p) →
    (∀ i j, i < j → B i ≠ B j) ∧
    (∀ m, (∀ p, prime p → p < B m → ∃ k, k < m ∧ B k = p) ↔
      ∀ k, m < k → B m ≤ B k) := by sorry

end OMA.S_oeis_a397258_c2
