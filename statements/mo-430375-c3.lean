-- corrects: mo-430375-c2
import Mathlib

/-!
# High-dimensional uniform distribution under quadratic and cubic moment constraints

Source: https://mathoverflow.net/questions/430375

`mo-430375-c2` only formalized the background observation that `x ↦ exp (a * x ^ 2 + b * x ^ 3)`
is Lebesgue integrable on `ℝ` if and only if `b = 0 ∧ a < 0`, so no exponential Gibbs density
exists for `b ≠ 0`; that part is retained below from `mo-430375-c2`. What was missing is the
actual question asked in the post: the asymptotic law of the uniform distribution on the shell
`S_n(m₁, m₂, δ) = {x ∈ ℝⁿ | (1/n) ∑ xᵢ² ∈ [m₁, m₁ + δ], (1/n) ∑ xᵢ³ ∈ [m₂, m₂ + δ]}`
as `n → ∞` and then `δ → 0⁺`.

This statement gives the complete answer for all `m₁ > 0`, `m₂ ∈ ℝ`, and `δ > 0`:
1. No Gibbs exponential density `∝ exp (a x² + b x³)` exists for `b ≠ 0` (from `mo-430375-c2`).
2. For all sufficiently large `n`, the shell `S_n(m₁, m₂, δ)` has finite positive Lebesgue volume,
   so the uniform probability measure `uniformShell m₁ m₂ δ n` on it is well defined.
3. For every fixed `k : ℕ` and bounded measurable `g : (Fin k → ℝ) → ℝ`, the `k`-dimensional
   marginal law converges as `n → ∞` to the `k`-fold product of `N(0, m₁ + δ)`, and as `δ → 0⁺`
   this limit converges to the `k`-fold product of `N(0, m₁)`.
4. One-outlier condensation accounts for the cubic moment: with probability tending to `1` as
   `n → ∞`, when `m₂ > 0` there is a unique coordinate at scale `m₂^(1/3) * n^(1/3)` while all
   other coordinates are `o(n^(1/3))`; when `m₂ + δ < 0` there is a unique coordinate at scale
   `-(-(m₂ + δ))^(1/3) * n^(1/3)` while all others are `o(n^(1/3))`; and when `0 ∈ [m₂, m₂ + δ]`
   all coordinates are `o(n^(1/3))`.
-/

namespace OMA.S_mo_430375_c3

open MeasureTheory ProbabilityTheory Filter

/-- The microcanonical shell in `ℝⁿ` defined by empirical second and third moment constraints. -/
def shell (m₁ m₂ δ : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∑ i, x i ^ 2) / (n : ℝ) ∈ Set.Icc m₁ (m₁ + δ) ∧
       (∑ i, x i ^ 3) / (n : ℝ) ∈ Set.Icc m₂ (m₂ + δ)}

/-- The uniform probability measure on `shell m₁ m₂ δ n` with respect to Lebesgue measure. -/
noncomputable def uniformShell (m₁ m₂ δ : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  ProbabilityTheory.cond volume (shell m₁ m₂ δ n)

/-- Projection onto the first `k` coordinates (padded by `0` when `n < k`). -/
def projPrefix (k n : ℕ) (x : Fin n → ℝ) : Fin k → ℝ :=
  fun i => if h : i.1 < n then x ⟨i.1, h⟩ else 0

/-- The `k`-fold i.i.d. centered Gaussian law with variance `v`. -/
noncomputable def gaussProd (k : ℕ) (v : ℝ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => ProbabilityTheory.gaussianReal 0 v.toNNReal)

/-- The asymptotic `n^(1/3)`-rescaled location of the single outlier, minimizing `|u|` on
`[m₂, m₂ + δ]`. -/
noncomputable def cbrtTarget (m₂ δ : ℝ) : ℝ :=
  if 0 < m₂ then m₂ ^ (1 / 3 : ℝ)
  else if m₂ + δ < 0 then -(-(m₂ + δ)) ^ (1 / 3 : ℝ)
  else 0

/-- The one-outlier condensation event at scale `n^(1/3)` with tolerance `ε`. -/
def outlierEvent (m₂ δ ε : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∃ i : Fin n,
    |x i / (n : ℝ) ^ (1 / 3 : ℝ) - cbrtTarget m₂ δ| ≤ ε ∧
    ∀ j : Fin n, j ≠ i → |x j / (n : ℝ) ^ (1 / 3 : ℝ)| ≤ ε}

theorem main :
    (∀ a b : ℝ,
      Integrable (fun x : ℝ => Real.exp (a * x ^ 2 + b * x ^ 3)) ↔ b = 0 ∧ a < 0) ∧
    (∀ m₁ m₂ δ : ℝ, 0 < m₁ → 0 < δ →
      ∀ᶠ n in atTop,
        0 < volume (shell m₁ m₂ δ n) ∧ volume (shell m₁ m₂ δ n) < ⊤) ∧
    (∀ m₁ m₂ δ : ℝ, 0 < m₁ → 0 < δ → ∀ k : ℕ,
      ∀ g : (Fin k → ℝ) → ℝ, Measurable g → (∃ C : ℝ, ∀ z, |g z| ≤ C) →
        Tendsto (fun n => ∫ x, g (projPrefix k n x) ∂(uniformShell m₁ m₂ δ n))
          atTop (nhds (∫ z, g z ∂(gaussProd k (m₁ + δ)))) ∧
        Tendsto (fun d => ∫ z, g z ∂(gaussProd k (m₁ + d)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ z, g z ∂(gaussProd k m₁)))) ∧
    (∀ m₁ m₂ δ ε : ℝ, 0 < m₁ → 0 < δ → 0 < ε →
      Tendsto (fun n => uniformShell m₁ m₂ δ n (outlierEvent m₂ δ ε n))
        atTop (nhds 1)) := by
  sorry

end OMA.S_mo_430375_c3
