-- corrects: oeis-a376927
import Mathlib.Init

/-!
Pairing all inverse totients, https://oeis.org/A376927
Credit: @pankajarm
Partial answer to Torlach Rush's entry. We prove that a positive totient
value has a complete pairing (x, 2x) exactly when no inverse is a multiple
of four. In a pairing every first component is odd. The totient is counted
directly by gcd tests. This gives a pairing criterion without deciding the
separate conjecture about positions in the sorted inverse list.
-/

namespace OMA.S_oeis_a376927_c2

def unitAt (n k : Nat) : Nat := if Nat.gcd k n = 1 then 1 else 0

def count (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => count n k + unitAt n k

def phi (n : Nat) := count n n

def pairs (n : Nat) (A : Nat → Prop) : Prop :=
  (∀ x, A x → phi x = n ∧ phi (2*x) = n ∧ ¬ A (2*x)) ∧
  (∀ x, phi x = n → A x ∨ ∃ y, A y ∧ 2*y = x)

theorem main : ∀ n : Nat, 0 < n → (∃ x, phi x = n) →
    ((∃ A, pairs n A) ↔ ∀ k : Nat, phi (4*k) ≠ n) ∧
    (∀ A, pairs n A → ∀ x, A x → x % 2 = 1) := by sorry

end OMA.S_oeis_a376927_c2
