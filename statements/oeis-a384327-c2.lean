-- corrects: oeis-a384327
import Mathlib

/-!
OEIS A384327, https://oeis.org/A384327
Compute the shortest positive return for every starting value. The search
keeps the set of endpoints reached in one through j steps, merging duplicates.
The quantitative lower bound also implies that the sequence tends to infinity.
-/

namespace OMA.S_oeis_a384327_c2

def Step (x y : ℕ) : Prop :=
  y = x + 1 ∨ (x % 2 = 0 ∧ y = x / 2) ∨ (x % 2 = 1 ∧ y = 3 * x + 1)

inductive Walk (n : ℕ) : ℕ → ℕ → Prop
  | start : Walk n 0 n
  | extend {j x y : ℕ} : Walk n j x → Step x y → Walk n (j + 1) y

def nextSet (x : ℕ) : Finset ℕ :=
  {x + 1, if x % 2 = 0 then x / 2 else 3 * x + 1}

def reached (n : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j + 1 => (insert n (reached n j)).biUnion nextSet

def search (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => if n ∈ reached n (j + 1) then search n j else j + 2

def a (n : ℕ) := search n (n + 1)

theorem main : ∀ n : ℕ, 0 < n →
    IsLeast {j : ℕ | 0 < j ∧ Walk n j n} (a n) ∧
    a n ≤ n + 1 ∧ n < 4 ^ a n := by sorry

end OMA.S_oeis_a384327_c2
