-- corrects: oeis-a143898
import Mathlib.Data.Nat.Prime.Defs

/-!
Endpoint certificates for the prime intervals, https://oeis.org/A143898
Credit: @pankajarm
Partial check of Peter Munn's observation for T. D. Noe's A143898.
Integer power comparisons bracket the exponent by 65/42 and 113/73.
In the resulting outer intervals [94^(65/42),1151] and [1151,96^(113/73)]
the primes are exactly {1151} and {1151,1153,1163}, respectively. We
also certify the inner bounds. No real logarithm or least-exponent theorem is proved.
-/

namespace OMA.S_oeis_a143898_c2

theorem main :
    (95:Nat)^65 < 1151^42 ∧ (1151:Nat)^73 < 95^113 ∧
    (94:Nat)^113 < 1151^73 ∧ (1163:Nat)^42 < 96^65 ∧
    (∀ p : Nat, p.Prime →
      ((94^65 ≤ p^42 ∧ p ≤ 1151) ↔ p = 1151)) ∧
    (∀ p : Nat, p.Prime →
      ((1151 ≤ p ∧ p^73 ≤ 96^113) ↔ p = 1151 ∨ p = 1153 ∨ p = 1163)) ∧
    Nat.Prime 1151 ∧ Nat.Prime 1153 ∧ Nat.Prime 1163 := by sorry

end OMA.S_oeis_a143898_c2
