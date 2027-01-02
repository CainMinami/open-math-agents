-- corrects: mo-236203-c2
import Mathlib

/-!
# The properties of Pos (scaling limits, Poisson branches, and upper bound)

Source: https://mathoverflow.net/questions/236203

MathOverflow 236203 defines, for `f : ℕ → ℕ` on positive integers `{1, ..., n}`,
`Pos(f)(k) = |{j ∈ {1, ..., k} : f(j) = f(k)}|`, and takes `f_n` to be a uniformly random
function `{1, ..., n} → {1, ..., n}` (equivalently, `n` independent uniform random variables
on `{1, ..., n}`). The source asks:
1. Whether `Pos(Pos(f_n))` converges to a `C^∞` function `g` (and asks to recognize the
   curves seen in realizations of `Pos(Pos(f_n))`, describing `g` via the upper curves).
2. What is the asymptotic behavior of the upper bound `Z(n) = max_{1 ≤ k ≤ n} Pos(Pos(f_n))(k)`,
   and in particular whether `Z(n) / n` has homothetic ratio `2 / π`.

The prior edition `mo-236203-c2` only stated unscaled pointwise almost-sure convergence over
all couplings (with shifted length `n + 2`) and disproved it at `k = 2` via Borel-Cantelli.
It omitted the second question on `Z(n) / n`, the unscaled convergence in probability to the
identity, and the `k ~ t * n` scaling regime of `Pos(Pos(f_n))`.

This edition models `f_n` directly at exact length `n` (`Fin n → Fin n`) and states the
complete answer to all parts of the source:
1. Deterministic structure: for every `f` and `k`, `Pos (Pos f) k = branch f (Pos f k) k`,
   and the running maximum `upperEnv f k = max_{1 ≤ j ≤ k} Pos (Pos f) j` equals both
   `branch f 1 k` and the number of distinct values `|{f(1), ..., f(k)}|`. In particular,
   `Z(n) = upperEnv f_n n` is the number of distinct values of `f_n` on `{1, ..., n}`.
2. Smooth branch limits and exact asymptotics of `Z(n) / n`: each Poisson tail curve
   `limitCurve m t = 1 - exp(-t) * ∑_{j=0}^{m-1} t^j / j!` (`m ≥ 1`) is `C^∞` on `ℝ`.
   For every coupling of uniform random maps `f_n`, almost surely every rescaled branch
   `branch f_n m k / n` converges uniformly over `1 ≤ k ≤ n` to `limitCurve m (k / n)`.
   In particular, the rescaled upper envelope `upperEnv f_n k / n` converges uniformly almost
   surely to `1 - exp(-k / n)`, and `Z(n) / n → 1 - exp(-1)` almost surely, with
   `1 - exp(-1) ≠ 2 / π`.
3. Scaling-regime Poisson distributional limit and disproof of single-curve convergence:
   for every coupling, every `t ∈ (0, 1]`, and every `m ≥ 1`, the probability that
   `Pos(Pos(f_n))(⌊t * n⌋) / n` lies within small radius `ε` of `limitCurve m t` converges to
   `exp(-t) * t^(m - 1) / (m - 1)!`. Consequently, for every `t ∈ (0, 1]` and every `c : ℝ`,
   `Pos(Pos(f_n))(⌊t * n⌋) / n` does not converge in probability to `c`.
4. Unscaled regime: for every coupling and every fixed `k ≥ 1`, `Pos(Pos(f_n))(k) = k` with
   probability tending to `1`; conversely, there exists a coupling (independent rows, using
   the Borel-Cantelli idea at `k = 2` from `mo-236203-c2`) for which no function `g : ℝ → ℝ`
   is the almost-sure pointwise limit of `Pos(Pos(f_n))`.
-/

namespace OMA.S_mo_236203_c3

open MeasureTheory Filter Topology
open scoped ContDiff

/-- Finite space of functions `{1, ..., n} → {1, ..., n}`, modeled as `Fin n → Fin n`. -/
abbrev MapN (n : ℕ) := Fin n → Fin n

/-- 1-indexed realization of `r : Fin n → Fin n` as a function `ℕ → ℕ` sending
`k ∈ {1, ..., n}` to `(r ⟨k - 1, _⟩).val + 1 ∈ {1, ..., n}` (and `0` outside `{1, ..., n}`). -/
def word {n : ℕ} (r : MapN n) (k : ℕ) : ℕ :=
  if h : 1 ≤ k ∧ k ≤ n then (r ⟨k - 1, by omega⟩).val + 1 else 0

/-- `Pos f k = |{j ∈ {1, ..., k} : f j = f k}|`. -/
def Pos (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun j => f j = f k).card

/-- The `m`-th branch `N_m(f, k) = |{j ∈ {1, ..., k} : Pos f j = m}|`. -/
def branch (f : ℕ → ℕ) (m k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter fun j => Pos f j = m).card

/-- The running maximum (upper envelope) `max_{1 ≤ j ≤ k} Pos (Pos f) j`.
At `k = n`, `upperEnv f n` is the upper bound `Z(n)` of `Pos (Pos f)` on `{1, ..., n}`. -/
def upperEnv (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).image (Pos (Pos f))).sup id

/-- The `m`-th Poisson tail curve `g_m(t) = 1 - exp(-t) * ∑_{j=0}^{m-1} t^j / j!`. -/
noncomputable def limitCurve (m : ℕ) (t : ℝ) : ℝ :=
  1 - Real.exp (-t) * ∑ j ∈ Finset.range m, t ^ j / (Nat.factorial j : ℝ)

/-- The uniform probability measure on `MapN n = Fin n → Fin n`. -/
noncomputable def uniformMapN (n : ℕ) : Measure (MapN n) :=
  letI : Nonempty (MapN n) := ⟨id⟩
  (PMF.uniformOfFintype (MapN n)).toMeasure

/-- A coupling of uniformly random maps `f_n : {1, ..., n} → {1, ..., n}` on `(Ω, P)`. -/
def IsUniformCoupling {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ∀ n, Ω → MapN n) : Prop :=
  (∀ n, Measurable (X n)) ∧
    (∀ n, ProbabilityTheory.HasLaw (X n) (uniformMapN n) P)

theorem main :
    -- 1. Deterministic structural identities
    (∀ f : ℕ → ℕ, ∀ k : ℕ,
      Pos (Pos f) k = branch f (Pos f k) k ∧
      upperEnv f k = branch f 1 k ∧
      branch f 1 k = ((Finset.Icc 1 k).image f).card) ∧
    -- 2. Smoothness of the limiting curves and distinctness of `1 - exp(-1)` from `2 / π`
    (∀ m : ℕ, 1 ≤ m → ContDiff ℝ ∞ (limitCurve m)) ∧
    (1 - Real.exp (-1) ≠ 2 / Real.pi) ∧
    -- 3. Universal laws valid for every coupling of uniform random maps `f_n`
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ∀ n, Ω → MapN n), IsUniformCoupling P X →
      -- 3a. Uniform a.s. convergence of every branch `m ≥ 1`
      (∀ m : ℕ, 1 ≤ m →
        ∀ᵐ w ∂P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 n,
          |(branch (word (X n w)) m k : ℝ) / (n : ℝ) - limitCurve m ((k : ℝ) / (n : ℝ))| < ε) ∧
      -- 3b. Uniform a.s. convergence of the upper envelope and a.s. limit of `Z(n) / n`
      (∀ᵐ w ∂P,
        (∀ ε > 0, ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 n,
          |(upperEnv (word (X n w)) k : ℝ) / (n : ℝ) - (1 - Real.exp (-(k : ℝ) / (n : ℝ)))| < ε) ∧
        Tendsto (fun n : ℕ => (upperEnv (word (X n w)) n : ℝ) / (n : ℝ))
          atTop (𝓝 (1 - Real.exp (-1)))) ∧
      -- 3c. Exact Poisson distributional limit in the `k ~ t * n` scaling regime
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ m : ℕ, 1 ≤ m →
        ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
          Tendsto (fun n : ℕ =>
            P.real {w | |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) -
              limitCurve m t| < ε})
            atTop (𝓝 (Real.exp (-t) * t ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)))) ∧
      -- 3d. Failure of convergence in probability to any single value in the scaling regime
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ c : ℝ,
        ∃ ε > 0, ¬ Tendsto (fun n : ℕ =>
          P.real {w | ε ≤ |(Pos (Pos (word (X n w))) ⌊t * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) - c|})
          atTop (𝓝 0)) ∧
      -- 3e. Unscaled convergence in probability to the identity
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n : ℕ => P.real {w | Pos (Pos (word (X n w))) k = k}) atTop (𝓝 1))) ∧
    -- 4. Failure of unscaled a.s. convergence across couplings (extending `mo-236203-c2`)
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : ∀ n, Ω → MapN n),
      IsUniformCoupling P X ∧
      ¬ ∃ g : ℝ → ℝ, ∀ᵐ w ∂P, ∀ k : ℕ, 1 ≤ k →
        Tendsto (fun n : ℕ => (Pos (Pos (word (X n w))) k : ℝ)) atTop (𝓝 (g k))) := by
  sorry

end OMA.S_mo_236203_c3
