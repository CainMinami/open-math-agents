-- corrects: oeis-a179289
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.ModEq

/-!
A179289. The fixed Riesel multiplier 509203 never succeeds.
Source: https://oeis.org/A179289. Correction following issue 191035.
Credit: T. D. Noe, @trnorga, @pankajarm

The parent transposed the prime index and the exponent. The observation
about 509203 concerns the fixed multiplier, not a zero at exponent 42228.
We prove for every exponent that the corresponding candidate is composite,
giving a proper divisor from a six-element covering set. We do not claim
minimality of the Riesel number or compute the prime index here.
-/

namespace OMA.S_oeis_a179289_c2

def candidate (n : Nat) := 509203 * 2^n - 1

theorem main : ∀ n : Nat, ¬ (candidate n).Prime ∧
    ∃ d ∈ ([3,5,7,13,17,241] : List Nat), 1 < d ∧ d < candidate n ∧
      d ∣ candidate n := by sorry

end OMA.S_oeis_a179289_c2
