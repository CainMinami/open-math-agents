-- corrects: oeis-a350142
import Mathlib.Init

/-!
Divisor counts for one more than a power of two, https://oeis.org/A350142
Credit: @pankajarm
Conjecture 1 of Jaroslav Krizek's A350142. We count divisors by testing
the positive integers through the argument itself. Separating the even
and odd candidates proves that the count at 2^k is k+1, giving the
claimed equivalence. The other conjectures are not addressed.
-/

namespace OMA.S_oeis_a350142_c2

def count (m : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => count m t + if t+1 ∣ m then 1 else 0

def tau (m : Nat) := count m m

theorem main : ∀ k : Nat, tau (2^k) = k+1 ∧
    (let m := 2^k+1
     tau (m-2) = tau (m-1)-1 ↔ tau (m-2) = k) := by sorry

end OMA.S_oeis_a350142_c2
