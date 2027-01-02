-- corrects: mo-358502
import Mathlib

/-!
Some statistics related to the abc conjecture, https://mathoverflow.net/questions/358502
Credit: @pankajarm

Background result on the `α = 0` row of the table (triples with `a = 1`): this class of good
triples is infinite. For every `n ≥ 1` the triple `(1, 3^(2^n) - 1, 3^(2^n))` is an abc triple with
`rad(abc) < c`, because `2^(n+2)` divides `3^(2^n) - 1` (the classical example). Here
`rad m` is the product of the distinct primes dividing `m`. Not covered: any heuristic for, or
result on, the distribution of `log a / log c`, which is what the question asks.
-/

namespace OMA.S_mo_358502_c2

/-- The radical: the product of the distinct prime factors. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- `(a, b, c)` is an abc triple with `a < b`. -/
def IsTriple (a b c : ℕ) : Prop := 0 < a ∧ a < b ∧ a + b = c ∧ Nat.Coprime a b

/-- A good triple: quality `log c / log rad(abc) > 1`, i.e. `rad(abc) < c`. -/
def IsGood (a b c : ℕ) : Prop := IsTriple a b c ∧ rad (a * b * c) < c

theorem main :
    (∀ n : ℕ, 1 ≤ n → IsGood 1 (3 ^ 2 ^ n - 1) (3 ^ 2 ^ n)) ∧
    (∀ N : ℕ, ∃ c > N, ∃ b, IsGood 1 b c) := by
  sorry

end OMA.S_mo_358502_c2
