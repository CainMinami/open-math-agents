-- corrects: mo-503909
import Mathlib

/-!
Products of two integers that share none of their digits, https://mathoverflow.net/questions/503909
Credit: @pankajarm

A natural number is cute if it is a product of two integers greater than 1 with no common decimal digit. The question asks
for the largest K such that infinitely many runs of K consecutive integers are cute. Partial answer: `main` proves
29 ≤ K ≤ 199. That is, runs of 29 consecutive cute numbers start arbitrarily far out, and among any 200 consecutive
numbers at least one is not cute. The exact value of K is left open (a comment reports K ≥ 31, which is not proved here).
The family for 29 is due to Matthew Bolan and Tom Sirgedas (comments); the bound 199 is the Puzzling SE argument
explained by Jack Edward Tisdell in the comments.
-/

namespace OMA.S_mo_503909_c2

/-- `n` is the product of two integers greater than `1` with no decimal digit in common. -/
def Cute (n : ℕ) : Prop :=
  ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ n = a * b ∧ ∀ d ∈ Nat.digits 10 a, d ∉ Nat.digits 10 b

/-- Arbitrarily far out there are 29 consecutive cute numbers, and no 200 consecutive numbers are all cute. -/
theorem main :
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ i < 29, Cute (n + i)) ∧
    (∀ n : ℕ, ∃ i < 200, ¬ Cute (n + i)) := by sorry

end OMA.S_mo_503909_c2
