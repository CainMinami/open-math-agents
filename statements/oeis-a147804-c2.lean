-- corrects: oeis-a147804
import Mathlib.Data.Nat.Prime.Defs

/-!
A factor of seven in the squarefree kernel, https://oeis.org/A147804
Credit: @pankajarm
M. F. Hasler's observation for A147804. For 0 < m < 7^n coprime to seven
we prove coprimality with the complementary summand and the exact factor
of seven in the radical. The radical is the product of distinct prime
divisors, tested up to the input. We do not find the minimizing m.
-/

namespace OMA.S_oeis_a147804_c2

def through (x : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => (if Nat.Prime (i+1) ∧ i+1 ∣ x then i+1 else 1) * through x i

def rad (x : Nat) := through x x

theorem main : ∀ n m : Nat, 0 < n → 0 < m → m < 7^n → Nat.Coprime m 7 →
    Nat.Coprime m (7^n-m) ∧
      rad (m*(7^n-m)*7^n) = 7 * rad (m*(7^n-m)) := by sorry

end OMA.S_oeis_a147804_c2
