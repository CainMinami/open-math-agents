-- corrects: oeis-a329126
import Mathlib

/-!
# The smallest trans-basic multiple of n has n ones (OEIS A329126)

Source: OEIS A329126, name: "a(n) is the least positive number which yields a multiple of n when its
decimal digits (which are necessarily 0's and 1's) are read in any base." Comments: "The number of
1's in a(n) is conjectured to be n", and "in general for every prime n the corresponding a(n) is
conjectured to contain 2+(n-1)^2 0's and 1's."

**What was wrong.** The earlier file let the decimal digits be larger than 1. Then 2 is a multiple
of 2 "in every base" and a(2) became 2 instead of 110. The accepted disproof uses this. The second
conjecture was missing.

**What changed.** The digits of the number are now 0 or 1, as the name says, and `main` states both
conjectures.

Notes.
* A string with digits 0 and 1 can be read in every base b >= 2. `Nat.ofDigits b` of the decimal
  digits is the value in base b.
* Base 1 is not needed: the base b = n + 1 already gives that the number of 1's is a multiple of n.
* Such numbers exist for every n (the entry gives one in its formula section), so the infimum is
  attained and a(n) > 0.
* The number of digits of a(n) is the length of the list of its decimal digits. For n = 2 it is 3 =
  2 + 1, for n = 3 it is 6 = 2 + 4, for n = 5 it is 18 = 2 + 16, as in the data.
* The entry says that the first 21 terms were verified to be minimal.
* For a prime p both claims have a short proof. Modulo p the value depends only on the number of 1's
  in each class of positive exponents modulo p - 1, each of these numbers must be a multiple of p,
  and the digit of b^0 must be 0. So some exponent is at least 1 + (p-1)^2, and the p exponents
  1, p, ..., 1 + (p-1)^2 give the least number. The open part is the first claim for composite n.
-/

namespace OMA.S_oeis_a329126_c2

/-- `m > 0` has only the decimal digits `0` and `1`, and read in any base `b ≥ 2` these digits
give a multiple of `n`. -/
def IsTransBasic (n m : ℕ) : Prop :=
  0 < m ∧ (∀ d ∈ Nat.digits 10 m, d ≤ 1) ∧ ∀ b : ℕ, 2 ≤ b → n ∣ Nat.ofDigits b (Nat.digits 10 m)

/-- A329126: the least such number. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | IsTransBasic n m}

/-- **Conjectures (A329126).** `a(n)` has exactly `n` digits `1`, and for a prime `p` the number
`a(p)` has `2 + (p-1)^2` digits. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (Nat.digits 10 (a n)).count 1 = n) ∧
      ∀ p : ℕ, p.Prime → (Nat.digits 10 (a p)).length = 2 + (p - 1) ^ 2 := by
  sorry

end OMA.S_oeis_a329126_c2
