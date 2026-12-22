import OMAReductions.R_oeis_a402173_R1

namespace OMA.R_oeis_a402173_R1_H2_R1

open Filter OMA.S_oeis_a402173

/-- Mod-30 wheel-lock bridge: every quadruple prime `(p, p + 2, 2p + 1, 2p + 3)` with `p ≠ 5`
satisfies `p % 30 = 29`, and the unique exception `p = 5` contributes `1 / estimate 1 n → 0`. -/
def H1 : Prop :=
  Tendsto
    (fun n : ℕ =>
      ((((Finset.range (10 ^ n)).filter fun p =>
          p % 30 = 29 ∧ p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime).card : ℝ) /
        estimate 1 n - partialConstant n))
    atTop (nhds 0) →
  Tendsto (fun n : ℕ => (count n : ℝ) / estimate 1 n - partialConstant n) atTop (nhds 0)

/-- Hardy–Littlewood remainder convergence restricted to the single progression `p % 30 = 29`. -/
def H2 : Prop :=
  Tendsto
    (fun n : ℕ =>
      ((((Finset.range (10 ^ n)).filter fun p =>
          p % 30 = 29 ∧ p.Prime ∧ (p + 2).Prime ∧ (2 * p + 1).Prime ∧ (2 * p + 3).Prime).card : ℝ) /
        estimate 1 n - partialConstant n))
    atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a402173_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_oeis_a402173_R1_H2_R1
