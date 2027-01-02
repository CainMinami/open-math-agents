-- corrects: oeis-a026741
import Mathlib

/-!
# A026741

Timothy Hopper's comment of 2017-02-26, https://oeis.org/A026741
(OEIS Foundation, CC BY-SA 4.0). We include the proposed modular
formula and its Fermat congruence alongside both conjectured identities.
Positive indices ensure the final quotient has nonzero denominator.
-/

namespace OMA.S_oeis_a026741_c2

def a (n p : ℕ) : ℕ := if n % p = 0 then n / p else n

theorem main : ∀ p n : ℕ, p.Prime → 0 < n →
    (¬ p ∣ n → n ^ (p - 1) % p = 1) ∧
    a n p = n * (1 + (p - 1) * (n ^ (p - 1) % p)) / p ∧
    Nat.lcm n p = p * a n p ∧ Nat.gcd n p = n / a n p := by
  sorry

end OMA.S_oeis_a026741_c2
