-- corrects: mo-44466
import Mathlib.Init

/-!
Effective upper bounds on prime gaps, https://mathoverflow.net/questions/44466
Credit: @pankajarm
Junkie and Terry Tao discuss results on primes between consecutive cubes.
This conditional reduction assumes that each interval (t³,(t+1)³) for t ≥ N
contains a prime. For each x ≥ N³ it bounds the gap to the very next prime
strictly by 6n² + 12n + 8, where n is the floor of the cube root of x.
No numerical threshold for the input theorem is asserted.
-/

namespace OMA.S_mo_44466_c2

def PrimeNumber (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem main : ∀ N : Nat,
    (∀ t : Nat, N ≤ t → ∃ p : Nat, PrimeNumber p ∧ t ^ 3 < p ∧ p < (t + 1) ^ 3) →
    ∀ x : Nat, N ^ 3 ≤ x →
    ∃ n p : Nat, n ^ 3 ≤ x ∧ x < (n + 1) ^ 3 ∧ PrimeNumber p ∧ x < p ∧
      (∀ q : Nat, PrimeNumber q → x < q → p ≤ q) ∧
      p - x < 6 * n ^ 2 + 12 * n + 8 := by sorry

end OMA.S_mo_44466_c2
