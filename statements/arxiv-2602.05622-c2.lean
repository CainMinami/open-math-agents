-- corrects: arxiv-2602.05622
import Mathlib

/-!
# Unbiased gap estimation, moments, and link smoothness for noisy comparisons

Source: https://arxiv.org/abs/2602.05622 (El Mahdi Chayti, Taha El Bakkali, and
Omar Saadi, *Nonsmooth Nonconvex Optimization from Noisy Comparisons: Unbiased
Gap Estimation and the Price of Preference Feedback*, Section 3, Theorem 3.6,
eq. `eq:prefixproduct`, and Section 5 logistic link constant).

Credit: @yhay81

Parent issue (`content/open_review.json`, 2026-12-13): the parent statement
`arxiv-2602.05622` states only Theorem 3.6(i) specialized to the logistic link
and Theorem 3.6(ii) (expected run length), omitting the general Theorem 3.6(i)
unbiasedness under geometric coefficient decay, Theorem 3.6(iii) (both the
general second-moment bound `2 C^2 θ (1 + θ) / (1 - θ)^3 * τ^2` and the exact
logistic second-moment series with its explicit `13 τ^2 (1 + κ)^2` bound),
Theorem 3.6(iv) (higher-moment finiteness in general and for all `q ≥ 0` in the
logistic case), the prefix-product covariance identity `eq:prefixproduct`, and
the logistic link smoothness constant `c_σ ≤ e^2 / 4` used in Section 5.

This corrected edition keeps the parent statement verbatim as conjunct 1 and
states:

1. Parent `arxiv-2602.05622` verbatim: logistic run-length `HasSum` (Theorem
   3.6(i)), geometric run-length `HasSum` (Theorem 3.6(ii)), and upper bound
   `1 + (p / (1 - p) + (1 - p) / p) ≤ 1 + 1 / (1 - α)`.
2. General Theorem 3.6(i) (unbiasedness): for any real sequence `c` with
   `|c (m + 1)| ≤ C * ρc ^ (m + 1)` and `α * ρc < 1`, the run-length estimator
   series sums to `τ * ∑' m, c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))`.
3. General Theorem 3.6(iii) (second moment): under `θ := α * max 1 ρc ^ 2 < 1`,
   the exact run-length second-moment series converges and is bounded by
   `2 * C ^ 2 * θ * (1 + θ) / (1 - θ) ^ 3 * τ ^ 2`.
4. Logistic Theorem 3.6(iii): for any `κ ≥ 0`, `α = 1 / (1 + exp (-κ))`,
   `p ∈ [1 - α, α]`, and `τ > 0`, the exact harmonic second-moment series
   converges and is bounded by `13 * τ ^ 2 * (1 + κ) ^ 2`.
5. Theorem 3.6(iv) (higher moments): for any `q ≥ 0`, the `q`-th absolute
   moment series converges whenever `α * max 1 ρc ^ q < 1`, and for the
   logistic link it converges for every `p ∈ (0, 1)` and every `q ≥ 0`.
6. Prefix-product covariance identity `eq:prefixproduct` on finite Bernoulli
   streams and the logistic link smoothness bound
   `(deriv σ s) ^ 2 / (σ t * (1 - σ t)) ≤ exp 2 / 4` for `|s - t| ≤ 1`
   (Section 5).

Note: this is an expository/corrected formalization of proved results in the
paper (no open problem is resolved here).

Not covered: Proposition 3.3 (complex contour Cauchy integral on the lens),
Lemma 4.1 (uniform sphere concentration), Theorems 4.2 and 4.3 (external
online-to-nonconvex conversion citation and SGD), Theorem 5.1 (Assouad lower
bound), and the probit/cauchit links.
-/

namespace OMA.S_arxiv_2602_05622_c2
noncomputable section

/-- Partial sums `S_k = ∑_{m=1}^k c_m`. -/
def partialCoef (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range k, c (m + 1)

/-- Logistic sigmoid `σ(t) = 1 / (1 + exp(-t))`. -/
def logistic (t : ℝ) : ℝ :=
  1 / (1 + Real.exp (-t))

/-- Probability weight of a length-`L` i.i.d. `Bernoulli(p)` bitstring. -/
def bernWeight (L : ℕ) (p : ℝ) (b : Fin L → Bool) : ℝ :=
  ∏ i : Fin L, if b i then p else 1 - p

/-- Indicator `A_m` that the first `m` bits are all `true`. -/
def prefA (L m : ℕ) (b : Fin L → Bool) : ℝ :=
  if ∀ i : Fin L, i.val < m → b i = true then 1 else 0

/-- Indicator `B_m` that the first `m` bits are all `false`. -/
def prefB (L m : ℕ) (b : Fin L → Bool) : ℝ :=
  if ∀ i : Fin L, i.val < m → b i = false then 1 else 0

theorem main :
    /- 1. Parent arxiv-2602.05622 verbatim -/
    (∀ (p α τ : ℝ), 0 < p → p < 1 → 1 - α ≤ p → p ≤ α → α < 1 → 0 < τ →
      HasSum (fun n : ℕ =>
        τ * (p ^ (n + 1) * (1 - p) - (1 - p) ^ (n + 1) * p) * (harmonic (n + 1) : ℝ))
        (τ * Real.log (p / (1 - p))) ∧
      HasSum (fun n : ℕ => p ^ (n + 1) + (1 - p) ^ (n + 1))
        (p / (1 - p) + (1 - p) / p) ∧
      1 + (p / (1 - p) + (1 - p) / p) ≤ 1 + 1 / (1 - α)) ∧
    /- 2. General Theorem 3.6(i) (unbiasedness) -/
    (∀ (c : ℕ → ℝ) (C ρc α p τ : ℝ),
      0 ≤ C → 0 ≤ ρc → 0 < α → α < 1 → α * ρc < 1 →
      1 - α ≤ p → p ≤ α → 0 < τ →
      (∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) →
      Summable (fun m : ℕ => |c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1))|) ∧
      HasSum (fun k : ℕ =>
        τ * (p ^ (k + 1) * (1 - p) - (1 - p) ^ (k + 1) * p) * partialCoef c (k + 1))
        (τ * ∑' m : ℕ, c (m + 1) * (p ^ (m + 1) - (1 - p) ^ (m + 1)))) ∧
    /- 3. General Theorem 3.6(iii) (second-moment bound) -/
    (∀ (c : ℕ → ℝ) (C ρc α p τ : ℝ),
      0 ≤ C → 0 ≤ ρc → 0 < α → α < 1 → α * (max 1 ρc) ^ 2 < 1 →
      1 - α ≤ p → p ≤ α → 0 < τ →
      (∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) →
      let θ := α * (max 1 ρc) ^ 2
      Summable (fun k : ℕ =>
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2) ∧
      ∑' k : ℕ,
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (partialCoef c (k + 1)) ^ 2 ≤
        2 * C ^ 2 * θ * (1 + θ) / (1 - θ) ^ 3 * τ ^ 2) ∧
    /- 4. Logistic Theorem 3.6(iii) (explicit 13 τ^2 (1 + κ)^2 bound) -/
    (∀ (κ p τ : ℝ), 0 ≤ κ →
      let α := logistic κ
      1 - α ≤ p → p ≤ α → 0 < τ →
      Summable (fun k : ℕ =>
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (harmonic (k + 1) : ℝ) ^ 2) ∧
      ∑' k : ℕ,
        τ ^ 2 * (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * (harmonic (k + 1) : ℝ) ^ 2 ≤
        13 * τ ^ 2 * (1 + κ) ^ 2) ∧
    /- 5. Theorem 3.6(iv) (higher moments, general and logistic) -/
    ((∀ (c : ℕ → ℝ) (C ρc α p τ q : ℝ),
      0 ≤ C → 0 ≤ ρc → 0 < α → α < 1 → 0 ≤ q → α * (max 1 ρc) ^ q < 1 →
      1 - α ≤ p → p ≤ α → 0 < τ →
      (∀ m : ℕ, |c (m + 1)| ≤ C * ρc ^ (m + 1)) →
      Summable (fun k : ℕ =>
        (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * |τ * partialCoef c (k + 1)| ^ q)) ∧
     (∀ (p τ q : ℝ), 0 < p → p < 1 → 0 < τ → 0 ≤ q →
      Summable (fun k : ℕ =>
        (p ^ (k + 1) * (1 - p) + (1 - p) ^ (k + 1) * p) * |τ * (harmonic (k + 1) : ℝ)| ^ q))) ∧
    /- 6. Prefix-product covariance identity eq. (prefixproduct) and logistic constant c_σ ≤ e^2 / 4 -/
    ((∀ (m n : ℕ) (p : ℝ), 1 ≤ m → 1 ≤ n →
      let L := max m n
      (∀ b : Fin L → Bool,
        (prefA L m b - prefB L m b) * (prefA L n b - prefB L n b) =
          prefA L L b + prefB L L b) ∧
      ∑ b : Fin L → Bool, bernWeight L p b *
          ((prefA L m b - prefB L m b) * (prefA L n b - prefB L n b)) =
        p ^ L + (1 - p) ^ L) ∧
     (∀ (t s : ℝ), |s - t| ≤ 1 →
      (deriv logistic s) ^ 2 / (logistic t * (1 - logistic t)) ≤ Real.exp 2 / 4)) := by
  sorry

end
end OMA.S_arxiv_2602_05622_c2
