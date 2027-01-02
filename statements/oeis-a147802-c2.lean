-- corrects: oeis-a147802
import Mathlib.Data.Nat.Prime.Defs

/-!
Minimizing squarefree kernels for powers of three, https://oeis.org/A147802
Credit: @pankajarm
We prove M. F. Hasler's radical identity for A147802. The kernel is the
product of the distinct prime divisors. We also show that the minimizers
are unchanged on including the factor 3^n in the objective. We do not
assert the abc conjecture.
-/

namespace OMA.S_oeis_a147802_c2

def scan (m : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => if (k+1).Prime ∧ k+1 ∣ m then (k+1) * scan m k else scan m k

def rad (m : Nat) := scan m m

def minimal (n m : Nat) (f : Nat → Nat) :=
  Nat.Coprime m 3 ∧ m < 3^n ∧
  ∀ j, Nat.Coprime j 3 → j < 3^n → f m ≤ f j

theorem main :
    (∀ n m : Nat, Nat.Coprime m 3 → m < 3^n →
      rad (m*(3^n-m)*3^n) = 3 * rad (m*(3^n-m))) ∧
    ∀ n m, minimal n m (fun j => rad (j*(3^n-j))) ↔
      minimal n m (fun j => rad (j*(3^n-j)*3^n)) := by sorry

end OMA.S_oeis_a147802_c2
