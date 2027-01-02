-- corrects: mo-368982-c2
import Mathlib

/-!
MathOverflow 368982 (https://mathoverflow.net/questions/368982).
Explicit origin-coefficient characterization of globally real-analytic,
divergence-free, Schwartz-decay vector fields on `ℝ^n` for `n ∈ {3, 4}`.

In `mo-368982-c2`, global real-analyticity of `u` was assumed as a hypothesis
and the coefficient criterion introduced an existential auxiliary family of
power series at every point of `ℝ^n`, rather than testing the origin Taylor
coefficients `c` directly. Here we reuse the `germ`, `axis`, and
`fieldConditions` definitions from `mo-368982-c2`, drop the assumed `u` and
global analyticity hypothesis, and characterize existence of a globally
real-analytic divergence-free Schwartz vector field `u` with origin Taylor
coefficients `c` purely in terms of `c`:
1. the formal divergence-free identities on `c` at the origin;
2. locally uniform geometric decay on `ℝ^n` of the explicit conformal
   continuation polynomials `contPoly c M N x`, obtained by composing the
   origin Taylor series with `t = -(1 / M) * log (1 - w)` (which maps a
   disk around `0` containing `1 - exp(-M)` into an arbitrarily thin complex
   neighborhood of `[0, 1]`);
3. Schwartz-type rapid decay of the corresponding conformal partial-derivative
   series built from `contDerivPoly c α M N x` for all sufficiently large `M`.
-/
namespace OMA.S_mo_368982_c3

open scoped Topology

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Coeff (n : ℕ) := (Fin n → ℕ) → V n

variable {n : ℕ}

def germ (c : Coeff n) (u : V n → V n) : Prop :=
  ∀ᶠ x in 𝓝 (0 : V n), ∀ i : Fin n,
    HasSum (fun j : Fin n → ℕ => c j i * ∏ k, x k ^ j k) (u x i)

def axis (i : Fin n) : V n := Pi.single i 1

def fieldConditions (u : V n → V n) : Prop :=
  (∀ x, (∑ i : Fin n, fderiv ℝ u x (axis i) i) = 0) ∧
  ∀ (m K : ℕ) (a : Fin m → Fin n), ∃ C : ℝ, ∀ x : V n,
    (1 + ‖x‖) ^ K * ‖iteratedFDeriv ℝ m u x (axis ∘ a)‖ ≤ C

/-- Coefficient of `w ^ N` in `(-log (1 - w)) ^ m`, defined by Cauchy product. -/
noncomputable def logPowCoeff : ℕ → ℕ → ℝ
  | 0, N => if N = 0 then 1 else 0
  | m + 1, N => ∑ k ∈ Finset.Icc 1 N, (1 / (k : ℝ)) * logPowCoeff m (N - k)

/-- Multi-indices in `ℕ ^ n` of total degree `m`. -/
def multiIndicesOfDegree (n m : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (m + 1)).filter
    (fun j => ∑ k : Fin n, j k = m)

/-- The `N`-th conformal-continuation polynomial of `c` with parameter `M`,
giving the `w ^ N` coefficient of the formal series `u ((-(1 / M) * log (1 - w)) • x)`. -/
noncomputable def contPoly (c : Coeff n) (M N : ℕ) (x : V n) : V n :=
  fun i => ∑ m ∈ Finset.range (N + 1),
    (logPowCoeff m N / (M : ℝ) ^ m) *
      ∑ j ∈ multiIndicesOfDegree n m, c j i * ∏ k : Fin n, x k ^ j k

/-- The `α`-th spatial partial derivative of `contPoly c M N` at `x`, expressed
explicitly as a finite linear combination of the origin Taylor coefficients `c`. -/
noncomputable def contDerivPoly (c : Coeff n) (α : Fin n → ℕ) (M N : ℕ) (x : V n) : V n :=
  fun i => ∑ r ∈ Finset.range (N + 1),
    (logPowCoeff (r + ∑ k : Fin n, α k) N / (M : ℝ) ^ (r + ∑ k : Fin n, α k)) *
      ∑ ℓ ∈ multiIndicesOfDegree n r,
        c (fun k => ℓ k + α k) i *
          ∏ k : Fin n, ((ℓ k + α k).descFactorial (α k) : ℝ) * x k ^ ℓ k

/-- Explicit criterion on the origin Taylor coefficients `c` alone. -/
def coeffCriterion (c : Coeff n) : Prop :=
  (∀ j : Fin n → ℕ,
    (∑ i : Fin n, ((j i + 1 : ℕ) : ℝ) * c (Function.update j i (j i + 1)) i) = 0) ∧
  (∀ x₀ : V n, ∃ (M : ℕ) (R ρ C : ℝ),
    0 < M ∧ 1 - Real.exp (-(M : ℝ)) < R ∧ 0 < ρ ∧
    ∀ (N : ℕ) (x : V n), ‖x - x₀‖ < ρ →
      ‖contPoly c M N x‖ * R ^ N ≤ C) ∧
  (∀ (α : Fin n → ℕ) (K : ℕ), ∃ C : ℝ, ∀ x : V n,
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ < M →
      ∃ v : V n,
        HasSum (fun N : ℕ => (1 - Real.exp (-(M : ℝ))) ^ N • contDerivPoly c α M N x) v ∧
        (1 + ‖x‖) ^ K * ‖v‖ ≤ C)

theorem main : ∀ (n : ℕ), n = 3 ∨ n = 4 →
    ∀ (c : Coeff n),
      (∃ u : V n → V n,
        AnalyticOnNhd ℝ u Set.univ ∧ germ c u ∧ fieldConditions u) ↔
      coeffCriterion c := by sorry

end OMA.S_mo_368982_c3
