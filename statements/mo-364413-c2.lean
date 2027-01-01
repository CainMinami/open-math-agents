-- corrects: mo-364413
import Mathlib

/-!
For consecutive primes q and r, the order modulo the primorial of q is the
least common multiple of the orders computed separately in the prime fields.
https://mathoverflow.net/questions/364413
-/

namespace OMA.S_mo_364413_c2

theorem main : ∀ q r : ℕ, q.Prime → r.Prime → q < r →
    (∀ p : ℕ, q < p → p < r → ¬ p.Prime) →
    IsLeast {k : ℕ | 0 < k ∧ r ^ k ≡ 1 [MOD primorial q]}
      (((Finset.range (q + 1)).filter Nat.Prime).lcm
        (fun p => orderOf (r : ZMod p))) := by sorry

end OMA.S_mo_364413_c2
