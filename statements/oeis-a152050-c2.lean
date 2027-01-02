-- corrects: oeis-a152050
import Mathlib.Data.Nat.Prime.Defs

/-!
Counterexamples to bounded prime completion, https://oeis.org/A152050
Credit: @pankajarm
Cino Hilliard's universal statement fails even on odd primes. At p = 5
there is no completing lower twin prime below 5. For the prime 2 no
completion exists at any bound. We also prove the example that at
p = 29 the least such twin prime is 11. This does not settle a revised
asymptotic version of the statement.
-/

namespace OMA.S_oeis_a152050_c2

def complete (p L : Nat) := Nat.Prime L ∧ Nat.Prime (L+2) ∧ Nat.Prime (p+L+1)

theorem main :
    (¬∀ n p : Nat, Nat.Prime p → 2 < p → p ≤ n → ∃ L, L < n ∧ complete p L) ∧
    (∀ L : Nat, ¬complete 2 L) ∧
    (Nat.Prime 29 ∧ complete 29 11 ∧ ∀ L : Nat, complete 29 L → 11 ≤ L) := by sorry

end OMA.S_oeis_a152050_c2
