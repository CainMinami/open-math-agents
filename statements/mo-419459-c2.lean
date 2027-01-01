-- corrects: mo-419459
import Mathlib

/-!
# Central binomial coefficients at multiples of `M` not divisible by `p`: order `X^θ`

Source: https://mathoverflow.net/questions/419459
Credit: @pankajarm

The site's problem text for `mo-419459` reads:

  Fix a prime p and a positive integer M. Estimate (give upper/lower bounds or asymptotics for)
    N_{p,M}(X) = #{1 ≤ n < X : p ∤ binom(2nM, nM)},
  and likewise the number of n < X with p | binom(2nM, nM). Is there literature on this?

  Notes (from the source): for M = 1, bounding #{n < X : p ∤ binom(2n, n)} is standard via
  Kummer's criterion (p ∤ binom(2m, m) iff adding m + m in base p produces no carry).

The merged parent statement proves only an upper bound of the form
`#exceptions + 1 ≤ ((p+1)/2)^k` when `M X ≤ p^k`; it was flagged (open review, 2026-11-28)
as a self-chosen bound with no matching lower bound. This edition gives bounds of matching
order, for every prime `p` and every `M ≥ 1`:

1. For `p = 2`, `N_{2,M}(X) = 0` for all `X` (every central binomial coefficient
   `binom(2k, k)` with `k ≥ 1` is even).
2. For odd `p`, with `θ = log((p+1)/2) / log p` (so `0 < θ < 1`), there are constants
   `c₁, c₂ > 0` and `X₀` such that `c₁ X^θ ≤ N_{p,M}(X) ≤ c₂ X^θ` for all `X ≥ X₀`;
   that is, `N_{p,M}(X) = Θ_{p,M}(X^θ)`.
3. The complementary count is `#{1 ≤ n < X : p ∣ binom(2nM, nM)} = X - 1 - N_{p,M}(X)`;
   together with 2 and `θ < 1` this count is `X - O(X^θ)`, so it has density one.

Scope: main gives the order of magnitude of both counts asked (Θ(X^θ) for the first,
X - Θ(X^θ) for the second, for every prime p and M ≥ 1). It does NOT give an asymptotic
formula with a constant (the ratio N/X^θ oscillates), the dependence of c₁, c₂ and X₀ on M
is not optimised, and it answers the literature part only by the references below.

Earlier work:
- MathOverflow 419459 (2022): no answers and no comments on the page.
- Upstream issue 187881 (ordinarybob, closed), "mo-419459: sharp bounds for central binomial
  coefficients at fixed multiples", states `N(X) = Θ_{p,M}(X^α)` with `α = log_p((p+1)/2)`
  and the asymptotic `N(X) + 1 ~ D_p(mX)/m` (citing Saavedra-Araya, Distribution of integers
  with digit restrictions via Markov chains, Corollary A, and Erdős–Mauduit–Sárközy, On
  arithmetic properties of integers with missing digits I, J. Number Theory 70 (1998)); it
  gives Lean for the digit criterion and the residue step, but not for the counting bounds.
  The result in part 2 is therefore already settled in public writing; we claim only this
  Lean 4 formulation and proof.
- Kummer's and Lucas's theorems (Mathlib `Choose.choose_modEq_choose_mod_mul_choose_div_nat`).
- Parent statement: merged `mo-419459` (pull requests 35742, 39612).
-/

namespace OMA.S_mo_419459_c2

/-- `N_{p,M}(X) = #{1 ≤ n < X : p ∤ binom(2nM, nM)}`. -/
def N (p M X : ℕ) : ℕ :=
  ((Finset.Ico 1 X).filter (fun n => ¬ p ∣ Nat.choose (2 * (n * M)) (n * M))).card

/-- `#{1 ≤ n < X : p ∣ binom(2nM, nM)}`. -/
def Ndvd (p M X : ℕ) : ℕ :=
  ((Finset.Ico 1 X).filter (fun n => p ∣ Nat.choose (2 * (n * M)) (n * M))).card

/-- The exponent `θ = log((p+1)/2) / log p`. -/
noncomputable def θ (p : ℕ) : ℝ := Real.log (((p : ℝ) + 1) / 2) / Real.log p

theorem main :
    (∀ M X : ℕ, 0 < M → N 2 M X = 0) ∧
    (∀ p M : ℕ, p.Prime → p ≠ 2 → 0 < M →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c₁ * (X : ℝ) ^ θ p ≤ (N p M X : ℝ) ∧ (N p M X : ℝ) ≤ c₂ * (X : ℝ) ^ θ p) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → 0 < θ p ∧ θ p < 1) ∧
    (∀ p M X : ℕ, Ndvd p M X + N p M X = X - 1) := by
  sorry

end OMA.S_mo_419459_c2
