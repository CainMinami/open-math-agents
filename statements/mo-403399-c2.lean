-- corrects: mo-403399
import Mathlib

/-!
MathOverflow 403399 asks for formulas for all three counts.
We give finite arithmetic sums. Each summand clips a product of absolute
differences to one, so repeated values contribute zero.
-/

namespace OMA.S_mo_403399_c2

open Finset

def countFormula (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 n, min 1 (∏ j ∈ Ico 1 i, Nat.dist (f i) (f j))

theorem main : ∀ n : ℕ, 1 ≤ n →
    ((Icc 1 n).image Nat.totient).card = countFormula Nat.totient n ∧
    ((Icc 1 n).image (fun i => Nat.totient i ^ i)).card =
      countFormula (fun i => Nat.totient i ^ i) n ∧
    ((Icc 1 n).image (fun i => Nat.totient i ^ (Nat.divisors i).card)).card =
      countFormula (fun i => Nat.totient i ^ (Nat.divisors i).card) n := by sorry

end OMA.S_mo_403399_c2
