-- corrects: oeis-a270414
import Mathlib

/-! OEIS A270414 conjectures that its terms are exactly 10 and the primes
in A249759. Both directions are restricted to m ≥ 2. -/
namespace OMA.S_oeis_a270414_c2

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

theorem main :
    ∀ m : ℕ, 2 ≤ m →
      ((Nat.Prime (sigma (m - 1)) ∧ Nat.Prime (sigma (Nat.totient m))) ↔
        (m = 10 ∨ (Nat.Prime m ∧ Nat.Prime (sigma (m - 1))))) := by sorry

end OMA.S_oeis_a270414_c2
