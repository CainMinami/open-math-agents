-- corrects: oeis-a056793
import Mathlib

namespace OMA.S_oeis_a056793_c2

def a056793 (n : ℕ) : ℕ := (Nat.lcmUpto n).divisors.card

def maxPrimePower (m : ℕ) : ℕ :=
  max 1 (m.primeFactors.sup fun p => p ^ m.factorization p)

noncomputable def a101207 (k : ℕ) : ℕ :=
  Nat.card {m : ℕ // 1 ≤ m ∧ maxPrimePower m = k}

/-- Irvine's partial sums identity, together with the prime-power formula
from A101207. At p^e the exponent of p is forced, and for q ≠ p
the number of choices is floor(log_q(p^e)) + 1 = ceil(log_q(p^e)). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a056793 n = ∑ k ∈ Finset.Icc 1 n, a101207 k) ∧
    (∀ p e : ℕ, p.Prime → 0 < e →
      a101207 (p ^ e) = ∏ q ∈ (Nat.primesLE (p ^ e)).erase p,
        (Nat.log q (p ^ e) + 1)) := by sorry

end OMA.S_oeis_a056793_c2
