-- corrects: mo-421186-c2
import Mathlib

/-!
# Average of the smallest Goldbach prime

Source: MathOverflow 421186, "How soon can we represent a number as the sum of two primes?",
https://mathoverflow.net/questions/421186.

For an even natural number `n` that can be represented as a sum of two primes, let `p_n` be the
smallest prime `p` such that `n - p` is also prime. The source asks for the limiting value, as
`x → ∞`, of
`(1 / x) * ∑_{n ≤ x} p_n - log x`,
where the sum runs over even `n ≤ x` that are sums of two primes and `log` is the natural
logarithm.

The previous edition `mo-421186-c2` only established that `p_n` is unbounded on even sums of two
primes, which does not determine the limiting value of the Cesàro average minus `log x`. This
edition states the full answer: the expression diverges to `+∞` as `x → ∞`.
-/

namespace OMA.S_mo_421186_c3

open scoped Classical

/-- An even natural number that can be written as the sum of two primes. -/
def IsEvenGoldbach (n : ℕ) : Prop :=
  Even n ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- For an even number `n` that is a sum of two primes, the smallest prime `p` such that
`n - p` is also prime. -/
noncomputable def smallestGoldbachPrime (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = n}

/-- As `x → ∞`, `(1 / x) * ∑_{n ≤ x} p_n - log x → +∞`, where the sum runs over even
natural numbers `n ≤ x` that are sums of two primes. -/
theorem main :
    Filter.Tendsto
      (fun x : ℝ =>
        (1 / x) * (∑ n ∈ (Finset.Icc 0 ⌊x⌋₊).filter IsEvenGoldbach,
          (smallestGoldbachPrime n : ℝ)) - Real.log x)
      Filter.atTop Filter.atTop := by
  sorry

end OMA.S_mo_421186_c3
