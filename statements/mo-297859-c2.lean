-- corrects: mo-297859
import Mathlib

/-!
# Expected optimal partitions of uniformly sampled coupons

Source: https://mathoverflow.net/questions/297859
(MathOverflow question 297859, score 3, 0 answers, 2 comments.)

Parent statement `statements/mo-297859.lean` (PR #36605, @connoranderson; proof PR #42584 by @Genbox,
2026-12-15 review) characterized the deterministic optimum for a fixed
multiplicity vector `c` (`minimumGroups c k = max (ceil (m / k)) (max c)` and
`maximumFull c k = max {t : t * k <= sum_a min (c a) t}`) and rewrote each
expectation as a multinomial sum over occupancy vectors, without giving closed
forms or asymptotics in `n`, `m`, and `k`.

What is stated here (in `theorem main`):
1. Parent statement verbatim: the deterministic characterizations of `fits`,
   `completeFull`, `minimumGroups`, and `maximumFull`, and the multinomial
   occupancy-average identities for both expectations.
2. Exact exceedance tail-sum formulas expressing both expectations as finite
   sums of explicit probabilities over thresholds `t`.
3. Exact closed-form formulas for `k = 1`, `n < k`, `m < k`, and `m = k`
   (`n.descFactorial k / n ^ k`), plus the deterministic formulas for `k = 2`
   (`maximumFull c 2 = min (m - max c) (m / 2)`) and `k = n`
   (`minimumGroups = max c`, `maximumFull = min c`).
4. Exact closed-form expectations for `n = 2, k = 2` and every `m : ℕ` via
   central binomial coefficients, together with the `sqrt m / 4` lower bound on
   their deviation from `m / 2` for all `m >= 1`.
5. Quantitative constant `O_{n, k}(1)` bounds for all `1 <= k < n` and `m >= 1`,
   universal `O(sqrt m)` bounds for all `1 <= k <= n` and `m : ℕ`, and the
   resulting first-order asymptotic limits `E[minimumGroups] / (m / k) -> 1`
   and `E[maximumFull] / (m / k) -> 1` as `m -> infty`.
6. The question's toy example `m = 10, n = 3, k = 2`, `c = ![6, 3, 1]`, giving
   `minimumGroups c 2 = 6` and `maximumFull c 2 = 4`.

Not covered: an elementary closed form for general `(n, m, k)` beyond the
multinomial and tail-sum formulas, and the exact Gaussian constant in the
second-order `sqrt m` term when `k = n >= 3`.

Parent statement credit: @connoranderson (PR #36605); parent proof: @Genbox (PR #42584).
Credit: @yhay81
-/

namespace OMA.S_mo_297859_c2
open Finset
abbrev Counts (n : ℕ) := Fin n → ℕ
abbrev Groups (b n : ℕ) := Fin b → Finset (Fin n)
def multiplicity {b n : ℕ} (G : Groups b n) (a : Fin n) : ℕ :=
  ∑ j, if a ∈ G j then 1 else 0
def occupied {m n : ℕ} (w : Fin m → Fin n) (a : Fin n) : ℕ :=
  ∑ i, if w i = a then 1 else 0
def fits {n : ℕ} (c : Counts n) (b k : ℕ) : Prop :=
  ∃ G : Groups b n, multiplicity G = c ∧ ∀ j, (G j).card ≤ k
def full {n : ℕ} (c : Counts n) (t k : ℕ) : Prop :=
  ∃ G : Groups t n, (∀ a, multiplicity G a ≤ c a) ∧ ∀ j, (G j).card = k
def completeFull {n : ℕ} (c : Counts n) (t k : ℕ) : Prop :=
  ∃ (b : ℕ) (G : Groups (t + b) n), multiplicity G = c ∧
    (∀ j, (G j).card ≤ k) ∧ ∀ j : Fin t, (G (j.castAdd b)).card = k
noncomputable def minimumGroups {n : ℕ} (c : Counts n) (k : ℕ) := sInf {b | fits c b k}
noncomputable def maximumFull {n : ℕ} (c : Counts n) (k : ℕ) := sSup {t | completeFull c t k}
def smallFormula {n : ℕ} (c : Counts n) (k : ℕ) := max (((∑ a, c a) + k - 1) / k) (univ.sup c)
def fullFormula {n : ℕ} (c : Counts n) (k : ℕ) :=
  (range ((∑ a, c a) + 1)).sup (fun t => if t * k ≤ ∑ a, min (c a) t then t else 0)
noncomputable def expectation (m n : ℕ) (f : Counts n → ℕ) : ℚ :=
  (∑ w : Fin m → Fin n, (f (occupied w) : ℚ)) / (n : ℚ) ^ m
noncomputable def occupancyAverage (m n : ℕ) (f : Counts n → ℕ) : ℚ :=
  (∑ c : Fin n → Fin (m + 1), if (∑ a, (c a).val) = m then
    (Nat.multinomial univ (fun a => (c a).val) : ℚ) * f (fun a => (c a).val) else 0) / (n : ℚ) ^ m

theorem main :
    (∀ {n b k : ℕ} (c : Counts n), fits c b k ↔ (∑ a, c a) ≤ b * k ∧ ∀ a, c a ≤ b) ∧
    (∀ {n t k : ℕ} (c : Counts n), 0 < k → (completeFull c t k ↔ t * k ≤ ∑ a, min (c a) t)) ∧
    (∀ {n k : ℕ} (c : Counts n), 0 < k →
      minimumGroups c k = smallFormula c k ∧ maximumFull c k = fullFormula c k) ∧
    (∀ m n k : ℕ, 0 < n → 0 < k →
      expectation m n (fun c => minimumGroups c k) = occupancyAverage m n (fun c => smallFormula c k) ∧
      expectation m n (fun c => maximumFull c k) = occupancyAverage m n (fun c => fullFormula c k)) ∧
    (∀ m n k : ℕ, 0 < n → 0 < k →
      expectation m n (fun c => minimumGroups c k) =
        (((m + k - 1) / k : ℕ) : ℚ) +
          ∑ t ∈ Ico ((m + k - 1) / k) m,
            (∑ w : Fin m → Fin n, if t < univ.sup (occupied w) then (1 : ℚ) else 0) / (n : ℚ) ^ m ∧
      expectation m n (fun c => maximumFull c k) =
        ∑ t ∈ Icc 1 (m / k),
          (∑ w : Fin m → Fin n, if t * k ≤ ∑ a, min (occupied w a) t then (1 : ℚ) else 0) /
            (n : ℚ) ^ m) ∧
    (∀ m n : ℕ, 0 < n →
      expectation m n (fun c => minimumGroups c 1) = (m : ℚ) ∧
      expectation m n (fun c => maximumFull c 1) = (m : ℚ)) ∧
    (∀ m n k : ℕ, 0 < n → n < k → expectation m n (fun c => maximumFull c k) = 0) ∧
    (∀ m n k : ℕ, 0 < n → m < k → expectation m n (fun c => maximumFull c k) = 0) ∧
    (∀ n k : ℕ, 0 < n → 0 < k →
      expectation k n (fun c => maximumFull c k) = (n.descFactorial k : ℚ) / (n : ℚ) ^ k) ∧
    (∀ {n : ℕ} (c : Counts n),
      fullFormula c 2 = min ((∑ a, c a) - univ.sup c) ((∑ a, c a) / 2)) ∧
    (∀ {n : ℕ} (hn : 0 < n) (c : Counts n),
      smallFormula c n = univ.sup c ∧
      fullFormula c n = univ.inf' ⟨⟨0, hn⟩, mem_univ _⟩ c) ∧
    (∀ r : ℕ,
      expectation (2 * r) 2 (fun c => minimumGroups c 2) =
        (r : ℚ) + (r : ℚ) * ((2 * r).choose r : ℚ) / 4 ^ r ∧
      expectation (2 * r) 2 (fun c => maximumFull c 2) =
        (r : ℚ) - (r : ℚ) * ((2 * r).choose r : ℚ) / 4 ^ r) ∧
    (∀ r : ℕ,
      expectation (2 * r + 1) 2 (fun c => minimumGroups c 2) =
        (2 * r + 1 : ℚ) / 2 + (2 * r + 1 : ℚ) * ((2 * r).choose r : ℚ) / (2 * 4 ^ r) ∧
      expectation (2 * r + 1) 2 (fun c => maximumFull c 2) =
        (2 * r + 1 : ℚ) / 2 - (2 * r + 1 : ℚ) * ((2 * r).choose r : ℚ) / (2 * 4 ^ r)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (1 / 4 : ℝ) * Real.sqrt m ≤
        (expectation m 2 (fun c => minimumGroups c 2) : ℝ) - (m : ℝ) / 2 ∧
      (1 / 4 : ℝ) * Real.sqrt m ≤
        (m : ℝ) / 2 - (expectation m 2 (fun c => maximumFull c 2) : ℝ)) ∧
    (∀ m n k : ℕ, 1 ≤ k → k < n → 1 ≤ m →
      (m : ℝ) / k ≤ (expectation m n (fun c => minimumGroups c k) : ℝ) ∧
      (expectation m n (fun c => minimumGroups c k) : ℝ) ≤
        (m : ℝ) / k + 1 + ((n - 1 : ℕ) : ℝ) * k / (4 * ((n - k : ℕ) : ℝ)) ∧
      (m : ℝ) / k - 1 - 4 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * k / ((n - k : ℕ) : ℝ) ^ 2 ≤
        (expectation m n (fun c => maximumFull c k) : ℝ) ∧
      (expectation m n (fun c => maximumFull c k) : ℝ) ≤ (m : ℝ) / k) ∧
    (∀ m n k : ℕ, 1 ≤ k → k ≤ n →
      (m : ℝ) / k ≤ (expectation m n (fun c => minimumGroups c k) : ℝ) ∧
      (expectation m n (fun c => minimumGroups c k) : ℝ) ≤ (m : ℝ) / k + 1 + Real.sqrt m ∧
      (m : ℝ) / k - 1 - ((n : ℝ) / k) * Real.sqrt m ≤
        (expectation m n (fun c => maximumFull c k) : ℝ) ∧
      (expectation m n (fun c => maximumFull c k) : ℝ) ≤ (m : ℝ) / k) ∧
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      Filter.Tendsto
        (fun m : ℕ => (expectation m n (fun c => minimumGroups c k) : ℝ) / ((m : ℝ) / k))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun m : ℕ => (expectation m n (fun c => maximumFull c k) : ℝ) / ((m : ℝ) / k))
        Filter.atTop (nhds 1)) ∧
    (minimumGroups ![6, 3, 1] 2 = 6 ∧ maximumFull ![6, 3, 1] 2 = 4) := by
  sorry

end OMA.S_mo_297859_c2
