-- corrects: oeis-a002162-c2
import Mathlib

/-!
# OEIS A002162: derivative-series conjecture and rational approximations to `log 2`

Source: https://oeis.org/A002162 (October 22, 2023 entry).

This edition corrects `oeis-a002162-c2`. The prior edition `oeis-a002162-c2` formalized only the
second, related claim for all `k ≥ 0` (with `c(0) = 0`), omitting the main conjecture on the
`r`-th derivative series of `P(x, k) = x (x + 1) ⋯ (x + k)` for all `k ≥ 0` and even `r ≥ 0`
with `r - 1 ≤ k` (equivalently `r ≤ k + 1` on `ℕ`).

This statement includes both claims:
1. For all `k ≥ 0` and even `r ≥ 0` with `r ≤ k + 1`, the series
   `∑_{n ≥ 1} (-1)^n * (d/dx)^r P(n, k) / P(n, k)^2` converges (as the limit of partial sums
   over `n ∈ Finset.Icc 1 N`) to `A * log 2 + B` for some rational numbers `A` and `B`.
2. For all `k ≥ 0`, there is a rational `c` (with `c = 0` when `k = 0`) such that
   `c + ((2k)!^3 / (16^k * k!^2)) * ∑_{n ≥ 1} (-1)^(n + k + 1) * (n + k) / P(n, 2k)^2`
   converges to `log 2`, retaining the second claim from `oeis-a002162-c2`.

Using limits of finite partial sums `Finset.Icc 1 N` handles conditional convergence at
`k = 0, r = 0` (where the series is `∑_{n ≥ 1} (-1)^n / n = -log 2`) and at `k = 0` in the
second claim, avoiding the `tsum` flaw of the original edition.
-/

namespace OMA.S_oeis_a002162_c3

open Filter Topology

/-- Rising product `P k x = x (x + 1) ⋯ (x + k)`. -/
def P (k : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range (k + 1), (x + (j : ℝ))

/-- General term `(-1)^n * (d/dx)^r P(n, k) / P(n, k)^2` for `n ≥ 1`. -/
noncomputable def derivTerm (r k n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * iteratedDeriv r (P k) (n : ℝ) / (P k (n : ℝ)) ^ 2

/-- Rational prefactor `(2k)!^3 / (16^k * k!^2)` in the related series. -/
def C (k : ℕ) : ℚ :=
  ((2 * k).factorial : ℚ) ^ 3 / (16 ^ k * (k.factorial : ℚ) ^ 2)

/-- General term `(-1)^(n + k + 1) * (n + k) / P(n, 2k)^2` for `n ≥ 1`. -/
noncomputable def seriesTerm (k n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + k + 1) * ((n + k : ℕ) : ℝ) / (P (2 * k) (n : ℝ)) ^ 2

theorem main :
    (∀ k r : ℕ, Even r → r ≤ k + 1 →
      ∃ A B : ℚ,
        Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, derivTerm r k n)
          atTop (𝓝 ((A : ℝ) * Real.log 2 + (B : ℝ)))) ∧
    (∀ k : ℕ, ∃ c : ℚ, (k = 0 → c = 0) ∧
      Tendsto (fun N : ℕ =>
          (c : ℝ) + (C k : ℝ) * ∑ n ∈ Finset.Icc 1 N, seriesTerm k n)
        atTop (𝓝 (Real.log 2))) := by
  sorry

end OMA.S_oeis_a002162_c3
