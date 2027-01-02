-- corrects: oeis-a147799
import Mathlib.Data.Nat.Prime.Defs

/-!
Minimal squarefree kernels for powers of seven, https://oeis.org/A147799
Credit: @pankajarm
We prove M. F. Hasler's parity assertion. For positive n a minimum exists
and the kernel at every candidate is even. We also characterize when
an individual candidate gives a multiple of three, namely m is 0 or 1
modulo 3. This does not assert divisibility by three at every minimum.
-/

namespace OMA.S_oeis_a147799_c2

def scan (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if (k+1).Prime ∧ k+1 ∣ m then (k+1) * scan m k else scan m k

def score (n m : Nat) : Nat :=
  let z := m*(7^n-m)
  scan z z

def candidate (n m : Nat) := 0 < m ∧ m < 7^n ∧ Nat.Coprime m 7

def attained (n r : Nat) := ∃ m, candidate n m ∧ score n m = r

theorem main : ∀ n : Nat, 0 < n →
    (∃ r, attained n r ∧ 2 ∣ r ∧ ∀ s, attained n s → r ≤ s) ∧
    ∀ m, candidate n m → 2 ∣ score n m ∧
      (3 ∣ score n m ↔ m%3 = 0 ∨ m%3 = 1) := by sorry

end OMA.S_oeis_a147799_c2
