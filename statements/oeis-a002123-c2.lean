-- corrects: oeis-a002123
import Mathlib

/-!
OEIS A002123 (https://oeis.org/A002123), MacMahon's sequence.
The table and Haskell program subtract earlier terms from the prime weight,
whereas the printed title subtracts them from the current term. We reconcile
the two conventions for every index and establish strict signs and growth.
The entry mentions Goldbach as motivation only. Index zero is padded by zero.
-/
namespace OMA.S_oeis_a002123_c2

def primesBelow (n : ℕ) := (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)

def weight (n : ℕ) : ℤ := if n.Prime then n else 0

def Recurrence (s : ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ ∀ n, 2 < n →
    a n + s * (∑ q ∈ primesBelow n, a (n - q)) = weight n

theorem main :
    (∃ a b, Recurrence 1 a ∧ Recurrence (-1) b) ∧
    ∀ a b, Recurrence 1 a → Recurrence (-1) b → ∀ n : ℕ,
      a n = (if n % 2 = 0 then -b n else b n) ∧
      (if n = 3 ∨ 5 ≤ n then 0 < b n else b n = 0) ∧
      2 * |a n| ≤ |a (n + 8)| := by sorry

end OMA.S_oeis_a002123_c2
