-- corrects: oeis-a104863
import Mathlib

/-!
https://oeis.org/A104863 (Ralf Stephan, 2010-11-15).
Check the complete displayed data against the one-based sequence, then
refute the printed conjecture and, independently, both proposed formulas.
The formulas would give a correction of −1 by Fibonacci addition.
That reading also fails, at index 33.
-/
namespace OMA.S_oeis_a104863_c2

/-- The consecutive terms at indices k+1 and k+2. -/
def pair : ℕ → ℕ × ℕ
  | 0 => (10, 30)
  | k + 1 =>
    let p := pair k
    (p.2, Nat.sqrt (p.1 ^ 2 + p.2 ^ 2))

def a (n : ℕ) : ℕ := (pair (n - 1)).1

theorem main :
    a 1 = 10 ∧ a 2 = 30 ∧
    (∀ k : ℕ, a (k+3) = Nat.sqrt (a (k+2) ^ 2 + a (k+1) ^ 2)) ∧
    (List.range 44).map (fun k => a (k+1)) =
      [10,30,31,43,53,68,86,109,138,175,222,282,358,455,578,735,935,1189,
       1512,1923,2446,3111,3957,5033,6402,8143,10358,13175,16759,21317,
       27116,34491,43873,55807,70987,90297,114859,146103,185845,236398,
       300703,382500,486547,618897] ∧
    (¬ ∀ n : ℕ, 17 ≤ n → a n = a (n-2) + a (n-4) + 1) ∧
    (¬ ∀ n : ℕ, 17 ≤ n → a n + 1 = a (n-2) + a (n-4)) ∧
    (¬ ∀ m : ℕ, 5 < m → a (2*m+1) = 4*Nat.fib m + 25*Nat.fib (m+1) + 1) ∧
    (¬ ∀ m : ℕ, 5 < m → a (2*m+2) = 8*Nat.fib m + 30*Nat.fib (m+1) + 1) := by
  sorry

end OMA.S_oeis_a104863_c2
