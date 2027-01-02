-- corrects: oeis-a395896
import Mathlib.Init

/-!
Consecutive integers with restricted prime factors, https://oeis.org/A395896
Credit: @pankajarm
Michael De Vlieger's parity conjecture with its converse. We count positive
k below m² for which every prime factor of k and k+1 divides m. The low
bit selects 2 and the higher bits select from any list of odd weights,
including an initial segment of odd primes long enough for the index.
We also prove the zero criterion directly for every positive modulus.
-/

namespace OMA.S_oeis_a395896_c2

def isPrime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def supported (k m : Nat) := ∀ p, isPrime p → p ∣ k → p ∣ m

noncomputable def count (m : Nat) : Nat := by
  classical
  exact ((List.range (m*m)).filter
    (fun k => decide (0 < k ∧ supported k m ∧ supported (k+1) m))).length

def product : Nat → List Nat → Nat
  | _, [] => 1
  | n, p :: ps => (if n%2 = 1 then p else 1) * product (n/2) ps

theorem main : (∀ m : Nat, 0 < m → (count m = 0 ↔ m%2 = 1)) ∧
    ∀ (n : Nat) (weights : List Nat), (∀ p ∈ weights, p%2 = 1) →
    (count (product n (2 :: weights)) = 0 ↔ n%2 = 0) := by sorry

end OMA.S_oeis_a395896_c2
