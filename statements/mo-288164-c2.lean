-- corrects: mo-288164
import Mathlib

/-!
# Asymptotic formula, polynomial, irrational number and uniformly distribution
Source: https://mathoverflow.net/questions/288164, asked by Hu xiyu.

The question counts the `n ≤ N` for which the integer part `[P(n)α]` is a value of a second
polynomial `Q`, where `α` is irrational and `P`, `Q` have positive integer coefficients. Its first
part asks in general terms whether an asymptotic estimate with a reasonable error term is possible;
it proposes no formula. The author then singles out `Q(m) = m ^ k + 1` as the typical case and
conjectures a formula, which is the definite yes/no question of the post (its "Problem 2"): for `α`
irrational and `P` a polynomial, could it be true that
`#{1 ≤ n ≤ N : ∃ m ∈ ℕ, [P(n)α] = m ^ k + 1} / N ^ (1/k) → 1` as `N → ∞`?

The earlier statement mo-288164 put no positivity or nonvanishing condition on `P`, so that the zero
polynomial was allowed.

How `main` matches the question. `main` is the conjectured formula itself, for every exponent `k`,
every `α` and every `P`. `hitCount P α k N` is the number of `n` in the displayed set, `[x]` is the
floor, `m` runs over `ℕ` with `0` included (this changes the count by a bounded amount only), and
the limit is the limit of the displayed quotient along the natural numbers `N`.
Conventions. Each of them only narrows the claim, so a counterexample to `main` is also one to every
wider reading, and none of them lets a degenerate case decide the question:
* `P` is nonconstant and all its coefficients, from the constant one to the leading one, are
  positive. This is the narrowest reading of "polynomial with positive integer coefficients"; in
  particular `P = 0` and constant `P` are excluded.
* `α > 0`; for `α < 0` the floor is negative and the set is empty.
* `k ≥ 2`; for `k = 1` the condition `[P(n)α] = m + 1` only says `[P(n)α] ≥ 1`, and the formula is
  trivially true.

Prior work: the post has no answer. The earlier statement mo-288164 (@YevhenDiachenko0) formalized
Problem 2, and its notes already mention a refutation with `P(n) = n + 1`, without giving the
argument; the proof filed for it used the zero polynomial instead. We found no published proof for a
nonzero `P`. The equidistribution theorem of H. Weyl, which the post itself mentions, is the
classical tool.
Related, on `k`-th powers in the sequences `[α n ^ c + β]` with real `c > 1`: Y. Shen, "kth powers in
a generalization of Piatetski-Shapiro sequences", https://doi.org/10.3934/math.20231143 (not used).
Statement and proof: @mjkang-estrella with Claude Opus 5.6.
-/

namespace OMA.S_mo_288164_c2

open Filter Topology Polynomial

/-- `P` is a nonconstant polynomial with positive integer coefficients: its degree is at least one
and each of its coefficients, from the constant term up to the leading one, is positive. -/
def PositiveCoefficients (P : ℤ[X]) : Prop :=
  0 < P.natDegree ∧ ∀ i ≤ P.natDegree, 0 < P.coeff i

/-- The number of integers `n` with `1 ≤ n ≤ N` for which there is a natural number `m` with
`[P(n)α] = m ^ k + 1`, where `[x]` is the integer part (floor) of `x`. -/
noncomputable def hitCount (P : ℤ[X]) (α : ℝ) (k N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧
    ∃ m : ℕ, ⌊((P.eval (n : ℤ) : ℤ) : ℝ) * α⌋ = (m : ℤ) ^ k + 1}.ncard

/-- The conjectured formula: for every exponent `k ≥ 2`, every positive irrational number `α` and
every nonconstant polynomial `P` with positive integer coefficients, the number of `1 ≤ n ≤ N` such
that `[P(n)α] = m ^ k + 1` for some natural number `m`, divided by `N ^ (1/k)`, tends to `1` as
`N → ∞`. -/
theorem main : ∀ k : ℕ, 2 ≤ k → ∀ α : ℝ, 0 < α → Irrational α →
    ∀ P : ℤ[X], PositiveCoefficients P →
      Tendsto (fun N : ℕ => (hitCount P α k N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_288164_c2
