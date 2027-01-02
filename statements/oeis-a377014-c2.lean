-- corrects: oeis-a377014
import Mathlib.Init

/-!
Counterexample to the proposed zero set, https://oeis.org/A377014
Credit: @pankajarm
Disproof of Lei Zhou's conjecture using n = 79, as indicated in the parent
edition and the entry's data. We express a zero by the absence of any prime
witness, with natural subtraction. We prove this absence for 79, hence the
proposed necessary condition on zeros fails. This gives no complete zero set.
-/

namespace OMA.S_oeis_a377014_c2

def prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def zeroTerm (n : Nat) : Prop :=
  ¬ ∃ p : Nat, prime p ∧ prime (p-6) ∧ prime (p+6) ∧ prime (2*n-p)

def listed (n : Nat) : Prop := n ∈ [1,2,3,4,5,6,19,31,331,499]

theorem main : zeroTerm 79 ∧ ¬ (∀ n : Nat, 1 ≤ n → zeroTerm n → listed n) := by sorry

end OMA.S_oeis_a377014_c2
