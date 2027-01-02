-- corrects: oeis-a351889
import Mathlib.Init

/-!
Exact binary period for the n-step Fibonacci sequence, https://oeis.org/A351889
Credit: @pankajarm
Partial answer to Chai Wah Wu's A351889. For every order n greater than one, any
binary sequence with the prescribed seed of n−1 zeros and a one, and
the n-step recurrence modulo two, has pure period n+1 and no smaller
positive eventual period. This covers exponent one of Conjecture 1.
No claim is made for higher powers of two.
-/

namespace OMA.S_oeis_a351889_c2

def window (u : Nat → Nat) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => window u t k + u (t+k)

theorem main : ∀ (n : Nat) (u : Nat → Nat), 1 < n →
    (∀ i, i+1 < n → u i = 0) → u (n-1) = 1 →
    (∀ t, u t < 2) → (∀ t, u (t+n) = window u t n % 2) →
    (∀ t, u (t+n+1) = u t) ∧
    ∀ p : Nat, 0 < p → (∃ N, ∀ t, N ≤ t → u (t+p) = u t) → n+1 ≤ p := by sorry

end OMA.S_oeis_a351889_c2
