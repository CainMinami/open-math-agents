-- corrects: oeis-a094043
import Mathlib.Data.Nat.Prime.Defs

/-!
Prime concatenations and missing admissible terms, https://oeis.org/A094043
Credit: @pankajarm
The parent of Robert G. Wilson v's A094043 included automatically excluded
last digits. For a greedy sequence we characterize occurrence at legal
opportunities, ignoring freshness in that test. If m is omitted, distinct
opportunities number at most the count of smaller positive integers of
the same primality. We verify the first three terms and leave general
coverage of numbers ending in 1, 3, 7 or 9 open.
-/

namespace OMA.S_oeis_a094043_c2

def digits (m : Nat) : Nat :=
  if m < 10 then 1 else digits (m/10)+1
termination_by m
decreasing_by omega

def cat (a : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => cat a i * 10^digits (a i) + a i

def opportunity (a : Nat → Nat) (i m : Nat) :=
  0 < m ∧ (m.Prime ↔ i%2 = 1) ∧
    (i = 0 ∨ Nat.Prime (cat a i * 10^digits m + m))

def fresh (a : Nat → Nat) (i m : Nat) := ∀ j, j < i → a j ≠ m

def greedy (a : Nat → Nat) :=
  a 0 = 1 ∧ ∀ i, opportunity a i (a i) ∧ fresh a i (a i) ∧
    ∀ m, opportunity a i m → fresh a i m → a i ≤ m

def smaller (m : Nat) := (List.range m).filter
  (fun x => decide (0 < x ∧ (x.Prime ↔ m.Prime)))

theorem main : ∀ a, greedy a →
    a 1 = 3 ∧ a 2 = 9 ∧
    (∀ m, (∃ i, a i = m) ↔ ∃ i, opportunity a i m ∧ m ≤ a i) ∧
    (∀ m, (∀ i, a i ≠ m) → ∀ L : List Nat, L.Nodup →
      (∀ i ∈ L, opportunity a i m) → L.length ≤ (smaller m).length) := by sorry

end OMA.S_oeis_a094043_c2
