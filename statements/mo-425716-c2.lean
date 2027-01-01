-- corrects: mo-425716
import Mathlib

/-!
# Ratio between relative totient function and totient function
Source: https://mathoverflow.net/questions/425716, asked by Chao Xu.

For `n ≥ 1` let `φ(n, x)` be the number of integers in the interval `[1, x]` that are
relatively prime to `n`, and let `φ(n)` be Euler's totient. The question asks: do there exist
constants `c₁, c₂ > 0` such that `φ(n, x) / φ(n) ≥ c₂ x / n` whenever `x ≥ c₁ log n`?
The asker remarks that the primorial example (`n` the product of the first `k` primes, `x` the
`k`-th prime) rules out small `c₁`, but not large `c₁`.

The earlier statement mo-425716 formalized only the asker's primorial remark `φ(p#, p) = 1`,
not the question itself.

Here `main` is the asker's claim itself, with his objects: `relTot n x` is `φ(n, x)`,
`Nat.totient n` is `φ(n)`, the constants `c₁, c₂` are positive reals, and the inequality is
required for all integers `n ≥ 1` and `x ≥ 1` with `c₁ log n ≤ x` (natural logarithm; another
base only rescales `c₁`). We take
`x` to be a positive integer, as in the asker's example; for real `x ≥ 1` one has
`φ(n, x) = φ(n, ⌊x⌋)`, and an integer counterexample is also a real one, so a refutation of
`main` refutes the real-`x` reading too. The side conditions `n ≥ 1`, `x ≥ 1` only weaken the
claim. The comment that `c₂ = 1` works (by blocks of length `n`) applies only to `x ≥ n`, as the
asker replied, so it does not settle the question.

Prior work: Ke Shi and Chao Xu, "Almost optimum ℓ-covering of ℤₙ" (arXiv:2207.05017),
Theorem 3, prove `φ(n, ℓ) = Ω((ℓ/n) φ(n))` for `ℓ > c log⁵ n` and `φ(n, ℓ) = Ω(ℓ / log ℓ)` for
`ℓ > c log n`; this does not decide the `c₁ log n` question asked here. On the asker's earlier
question (MathOverflow 252846), Lucia's answer uses the fundamental lemma of sieve theory to get
`φ(n, x) ~ x φ(n)/n` for `x ≥ (log n)^{2u}` with `u` slowly growing; it does not treat
`x` of order `log n` either.

Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_mo_425716_c2

/-- `relTot n x` is `φ(n, x)`: the number of integers `m` with `1 ≤ m ≤ x` and `gcd(m, n) = 1`. -/
def relTot (n x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun m => Nat.Coprime m n)).card

/-- There are constants `c₁, c₂ > 0` such that for all integers `n ≥ 1` and `x ≥ 1` with
`x ≥ c₁ log n` one has `φ(n, x) / φ(n) ≥ c₂ x / n`. -/
theorem main : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n x : ℕ, 1 ≤ n → 1 ≤ x →
    c₁ * Real.log n ≤ x → c₂ * x / n ≤ (relTot n x : ℝ) / (Nat.totient n) := by
  sorry

end OMA.S_mo_425716_c2
