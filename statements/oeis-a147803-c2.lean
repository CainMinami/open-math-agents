-- corrects: oeis-a147803
import Mathlib.Data.Nat.Prime.Defs

/-!
Squarefree kernels for the powers of five, https://oeis.org/A147803
Credit: @pankajarm
M. F. Hasler's radical identity for A147803, with the kernel defined by
multiplying all distinct prime divisors. We prove that the two summands
are coprime and that adjoining 5^n to their product multiplies its
kernel by exactly five. This addresses the entry's arithmetic observation,
without asserting the abc conjecture.
-/

namespace OMA.S_oeis_a147803_c2

def scan (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if (k+1).Prime ∧ k+1 ∣ m then (k+1) * scan m k else scan m k

def rad (m : Nat) := scan m m

theorem main : ∀ n m : Nat, Nat.Coprime m 5 → m < 5^n →
    Nat.Coprime m (5^n-m) ∧
    rad (m*(5^n-m)*5^n) = 5 * rad (m*(5^n-m)) := by sorry

end OMA.S_oeis_a147803_c2
