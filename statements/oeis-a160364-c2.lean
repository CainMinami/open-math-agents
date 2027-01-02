-- corrects: oeis-a160364
import Mathlib.Init

/-!
Two-statistic descent implies Collatz convergence, https://oeis.org/A160364
Credit: @pankajarm
Vladimir Shevelev's conditional implication, generalized to any pair
of natural statistics. The state n represents the odd input 2n+1,
and every accelerated step must satisfy the precise power-of-two
relation. We deduce ordinary Collatz convergence from eventual descent
at each positive state. No descent condition is asserted unconditionally.
-/

namespace OMA.S_oeis_a160364_c2

inductive reaches : Nat → Prop where
  | one : reaches 1
  | even (n : Nat) : reaches n → reaches (2*n)
  | odd (n : Nat) : reaches (3*(2*n+1)+1) → reaches (2*n+1)

def run (F : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => run F k (F n)

def drops (a b : Nat → Nat) (n m : Nat) :=
  (a m < a n ∧ b m ≤ b n) ∨ (a m ≤ a n ∧ b m < b n)

theorem main : ∀ F a b : Nat → Nat,
    (∀ n, ∃ e : Nat, 3*(2*n+1)+1 = 2^e*(2*F n+1)) →
    (∀ n, 0 < n → ∃ k, drops a b n (run F k n)) →
    ∀ m : Nat, 0 < m → reaches m := by sorry

end OMA.S_oeis_a160364_c2
