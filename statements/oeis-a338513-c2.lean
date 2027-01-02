-- corrects: oeis-a338513
import Mathlib.Init

/-!
A family of spurious Chvátal sequences, https://oeis.org/A338513
Credit: @pankajarm
Partial answer for Stefano Spezia's entry. At every length n ≥ 5 the
degree sequence (n−3,n−1,…,n−1) is nondecreasing, has even sum, satisfies
Chvátal's condition and has no simple graph realization. Matrices use
indices zero through n−1 and the criterion uses one-based positions.
This construction does not address the limiting ratios of Bauer et al.
-/

namespace OMA.S_oeis_a338513_c2

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total f k + f k

def sum (n : Nat) (f : Nat → Nat) := f 0 + total (fun i => f (i+1)) (n-1)

def graphical (n : Nat) (d : Nat → Nat) : Prop :=
  ∃ A : Nat → Nat → Bool, (∀ i, i < n → A i i = false) ∧
    (∀ i j, i < n → j < n → A i j = A j i) ∧
    ∀ i, i < n → sum n (fun j => (A i j).toNat) = d i

def degrees (n i : Nat) := if i = 0 then n-3 else n-1

theorem main : ∀ n : Nat, 5 ≤ n →
    (∀ i j, i ≤ j → j < n → degrees n i ≤ degrees n j ∧ degrees n j < n) ∧
    2 ∣ sum n (degrees n) ∧
    (∀ i : Nat, 1 ≤ i → 2*i < n →
      degrees n (i-1) > i ∨ degrees n (n-i-1) ≥ n-i) ∧
    ¬ graphical n (degrees n) := by sorry

end OMA.S_oeis_a338513_c2
