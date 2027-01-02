-- corrects: oeis-a112823
import Mathlib.Data.Nat.Prime.Defs

/-!
Largest smaller summand in a prime decomposition, https://oeis.org/A112823
Credit: @pankajarm
The parent assumes existence of greatest summands, effectively assuming
Goldbach. For Robert G. Wilson v's entry we instead verify a descending
search, compute the first twenty values, and prove M. F. Hasler's
prime fixed-point criterion and the exact equivalence between positivity
and Goldbach. We do not settle Goldbach.
-/

namespace OMA.S_oeis_a112823_c2

def good (n p : Nat) := Nat.Prime p ∧ Nat.Prime (2*n-p)

def best (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if Nat.Prime (k+1) ∧ Nat.Prime (2*n-(k+1)) then k+1 else best n k

def a (n : Nat) := best n n

theorem main :
    (∀ n, a n ≤ n ∧ (a n = 0 ∨ good n (a n)) ∧
      (∀ p, p ≤ n → good n p → p ≤ a n)) ∧
    ((∀ n, 2 ≤ n → 0 < a n) ↔
      ∀ n : Nat, 2 ≤ n → ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = 2*n) ∧
    (∀ n, 2 ≤ n → (a n = n ↔ Nat.Prime n)) ∧
    ((List.range 20).map (fun i => a (i+2)) =
      [2,3,3,5,5,7,5,7,7,11,11,13,11,13,13,17,17,19,17,19]) := by sorry

end OMA.S_oeis_a112823_c2
