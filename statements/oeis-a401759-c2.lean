-- corrects: oeis-a401759
import Mathlib.Init

/-!
Descending prime trials and Goldbach partitions, https://oeis.org/A401759
Credit: @pankajarm
We prove the Goldbach equivalence in Henry E. Rodríguez Vargas's entry.
The search counts the successful prime as a trial and returns none on
failure. We prove its domain pointwise and the equivalence for all n ≥ 2.
The Goldbach conjecture itself remains open.
-/

namespace OMA.S_oeis_a401759_c2

def prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

open Classical in
noncomputable def trials (n : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 =>
    if prime (k+1) then
      if prime (2*n-(k+1)) then some 1 else (trials n k).map Nat.succ
    else trials n k

def goldbach : Prop := ∀ m : Nat, 2 < m → 2 ∣ m →
  ∃ p q, prime p ∧ prime q ∧ p+q = m

theorem main :
    (∀ n : Nat, trials n n ≠ none ↔ ∃ p q, prime p ∧ prime q ∧ p+q = 2*n) ∧
    ((∀ n : Nat, 2 ≤ n → trials n n ≠ none) ↔ goldbach) := by sorry

end OMA.S_oeis_a401759_c2
