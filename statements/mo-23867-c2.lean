-- corrects: mo-23867
import Mathlib

/-!
# Number of distinct prime factors of logarithmically rough numbers

Source: https://mathoverflow.net/questions/23867
Credit: Dror Speiser (comments https://mathoverflow.net/questions/23867#comment49813_23867 and
https://mathoverflow.net/questions/23867#comment50997_23867); formalized by Claude Code
(Claude Opus) agents.

The question recalls the standard bound
`ω(N) ≤ (log N / log log N) * (1 + O(1 / log log N))` for the number `ω(N)` of distinct prime
factors of `N`, and asks whether tighter bounds are known when `N` is logarithmically rough:
for some fixed constant `c > 0`, no prime factor of `N` is smaller than `c * log N`.

It was settled in the comments. Dror Speiser (comment 49813) answers that for every fixed `c`
"the bound is exactly the same": a product `N` of the primes in a range `(y, x]` with
`y ≈ c * x / (c + 1)` is `c`-rough and has `ω(N) ~ log N / log log N`; comment 50997 gives the
calculation. So rough numbers do not admit a tighter bound.

Earlier edition: `statements/mo-23867.lean`. Its `main` is kept below, word for word, as the
first conjunct. It states only the elementary inequality `k ^ ω(N) ≤ N` when every prime factor
of `N` is at least `k`, which gives an upper bound but does not address the question (whether
the bound can be improved for rough numbers).

This edition states, besides the earlier `main`, for every `c > 0`:
1. the upper bound: every `c`-rough `N` with `c * log N > 1` has
   `ω(N) ≤ log N / log (c * log N)`, which is `(log N / log log N) * (1 + O(1 / log log N))`;
2. the bound cannot be tightened: there is a constant `C > 0` such that there are arbitrarily
   large squarefree `c`-rough `N` with
   `ω(N) ≥ (log N / log log N) * (1 - C / log log N)`.
Together: on `c`-rough numbers the largest value of `ω(N)` is still
`(log N / log log N) * (1 + O(1 / log log N))`, the same shape as the general bound; neither the
main term nor the order of the error term can be improved. (Part 2 is slightly stronger than the
asymptotic `ω(N) ~ log N / log log N` computed in the comments.)

Conventions: `ω(N)` is `N.primeFactors.card`, the number of distinct prime factors; the
witnesses in part 2 are squarefree, so part 2 holds as well for the number of prime factors
counted with multiplicity. `log` is `Real.log`. "`c`-rough" means every prime factor `p` of `N`
satisfies `c * log N ≤ p`. The constant `C` may depend on `c`.
-/

namespace OMA.S_mo_23867_c2

theorem main :
    (∀ (N k : ℕ) (hN : 0 < N) (hk : ∀ p ∈ N.primeFactors, k ≤ p),
      k ^ N.primeFactors.card ≤ N) ∧
    ∀ c : ℝ, 0 < c →
      (∀ N : ℕ, 1 < c * Real.log N → (∀ p ∈ N.primeFactors, c * Real.log N ≤ p) →
        (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log (c * Real.log N)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M < N ∧ Squarefree N ∧
        (∀ p ∈ N.primeFactors, c * Real.log N ≤ p) ∧
        Real.log N / Real.log (Real.log N) * (1 - C / Real.log (Real.log N)) ≤
          N.primeFactors.card := by
  sorry

end OMA.S_mo_23867_c2
