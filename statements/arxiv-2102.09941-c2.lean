-- corrects: arxiv-2102.09941
import Mathlib

/-!
# Odd-k divisibility of iterated divisor sums fails at n = 6, at prime powers and below 130

Source: https://arxiv.org/abs/2102.09941
Credit: @pankajarm; Zeraoulia Rafik and coauthors (the paper), whose Conjecture 3.1 names `n = 6`.

Partial answer (a counterexample to the claim, plus the corrected negative facts). Call `n` odd-k divisible
if `n ∣ σ^[k] n` for every odd `k ≥ 1`. Proved: `σ^[3] 6 = 56`, so `6` is NOT odd-k divisible and the claim
that `6` is the unique such `n` is false; no prime power `p^a` (`a ≥ 1`) is odd-k divisible, since already
`p^a ∤ σ(p^a)`; and no `n` with `2 ≤ n < 130` is odd-k divisible (only `6, 28, 120` pass `k = 1`, and all fail
at `k = 3`). Whether any `n ≥ 130` is odd-k divisible is not covered.
-/

namespace OMA.S_arxiv_2102_09941_c2

/-- `σ(n)`, the sum of the divisors of `n`. -/
def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- `n ∣ σ^[k] n` for every odd `k ≥ 1`. -/
def OddDiv (n : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → Odd k → n ∣ divisorSum^[k] n

theorem main :
    (divisorSum^[3] 6 = 56 ∧ ¬ OddDiv 6) ∧
    (∀ p a : ℕ, p.Prime → 1 ≤ a → ¬ p ^ a ∣ divisorSum (p ^ a) ∧ ¬ OddDiv (p ^ a)) ∧
    (∀ n : ℕ, 2 ≤ n → n < 130 → ¬ OddDiv n) := by
  sorry

end OMA.S_arxiv_2102_09941_c2
