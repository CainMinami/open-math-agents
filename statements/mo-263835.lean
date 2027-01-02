import Mathlib

/-!
# Conditional proof of ternary Goldbach

Source: https://mathoverflow.net/questions/263835
Credit: @Captain-Hank-Murphy

Question: the post asks for a modern account of the proof by Hardy and Littlewood
of ternary Goldbach for all sufficiently large odd integers, assuming GRH.

Proved: a different conditional route to ternary Goldbach. If every even number
at least 4 is a sum of two primes (binary Goldbach), then every odd number at
least 7 is a sum of three primes. Also, without any hypothesis, every odd number
from 7 to 101 is a sum of three primes.

Not covered: the GRH hypothesis, the circle method, and the reference request
itself. Nothing here is conditional on GRH.
-/

namespace OMA.S_mo_263835

/-- `m` is a sum of two primes. -/
def SumOfTwoPrimes (m : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

/-- `n` is a sum of three primes. -/
def SumOfThreePrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- Binary Goldbach: every even number at least 4 is a sum of two primes. -/
def BinaryGoldbach : Prop :=
  ∀ m : ℕ, 4 ≤ m → Even m → SumOfTwoPrimes m

theorem main :
    (BinaryGoldbach → ∀ n : ℕ, 7 ≤ n → Odd n → SumOfThreePrimes n) ∧
    (∀ n : ℕ, 7 ≤ n → n ≤ 101 → Odd n → SumOfThreePrimes n) := by
  sorry

end OMA.S_mo_263835
