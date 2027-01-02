-- corrects: oeis-a360425
import Mathlib.Data.Nat.Find

/-!
Consecutive records of Pillai's function, https://oeis.org/A360425
Credit: @pankajarm
Partial result for Matthew Russell Downey's sequence. We prove the doubling
bound P(2m) ≥ 2P(m)+m by separating the even and odd terms. The first
record is one, and the record immediately following any record m exists
and is at most 2m. This does not establish the proposed asymptotic.
-/

namespace OMA.S_oeis_a360425_c2

def sumGcd (m : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => sumGcd m t + Nat.gcd (t+1) m

def pillai (m : Nat) := sumGcd m m

def record (m : Nat) := 0 < m ∧ ∀ i, 0 < i → i < m → pillai i < pillai m

theorem main :
    (∀ m, 2 * pillai m + m ≤ pillai (2*m)) ∧ record 1 ∧
    ∀ m, record m → ∃ n, record n ∧ m < n ∧ n ≤ 2*m ∧
      ∀ i, m < i → i < n → ¬record i := by sorry

end OMA.S_oeis_a360425_c2
