-- corrects: arxiv-2209.06757
import Mathlib

/-!
# Intermediate multiplicity-induced dominancy for retarded delay systems

Islam Boussaada, Guilherme Mazanti, Silviu-Iulian Niculescu, and Amina Benarab,
*MID Property for Delay Systems: Insights on Spectral Values with Intermediate Multiplicity*,
Proposition 2(1) (eq. (5)), Theorem `thm:max-mult` (eq. (eq:Delta-max-mult)),
eq. (eq:Delta-F), eq. (eq:proof-Hille), and Proposition `m3` (eqs. (DeltaPendulum)–(eq:kd-kp)).
https://arxiv.org/abs/2209.06757

Correction to `arxiv-2209.06757`: the parent statement formalizes only the
elementary eigenvalue-norm bound Proposition 2(1), eq. (5), rather than the
paper's intermediate multiplicity-induced-dominancy (MID) theory. The parent
statement carries no `Credit:` line.
Credit: @yhay81

This theorem states:

1. the parent statement `arxiv-2209.06757` verbatim (Proposition 2(1), eq. (5));
2. the exact integral-by-parts identity `eq:integral-p-exp` for any polynomial
   `p : Polynomial ℝ` and nonzero `z : ℂ`;
3. Theorem `thm:max-mult`: for all `n ≥ 1`, `m ≥ 1`, `τ > 0`, `λ₀ ∈ ℝ`, a
   retarded-type quasipolynomial `Δ(λ) = P₀(λ) + exp(-τ λ) P_τ(λ)` with `P₀`
   monic of degree `n` and `deg P_τ ≤ m` has `λ₀` as a root of multiplicity at
   least `n + m` (all derivatives `k < n + m` vanishing at `λ₀`) if and only if
   there exists `A : ℝ` such that
   `Δ(λ) = τ^m (λ - λ₀)^(n+m) / (m-1)! * ∫₀¹ t^(m-1) (1 - t)^(n-1) (1 - A t) exp(-t τ (λ - λ₀)) dt`,
   together with the exact `(n + m)`-th derivative formula
   `Δ^(n+m)(λ₀) = τ^m (n - 1)! (n + m - A m)` (so multiplicity equals `n + m`
   if and only if `A ≠ (n + m) / m`);
4. the exact Kummer-type factorization `eq:Delta-F` expressing the integral
   representation in terms of the confluent hypergeometric series `Φ(m, n+m, ·)`
   and `Φ(m, n+m+1, ·)` with coefficients `(1-A)(n-1)!/(n+m-1)!` and
   `A n!/(n+m)!`;
5. the Hille/Liouville half-plane identity `eq:proof-Hille`: if `W` is a
   `C²` function satisfying `W''(t z*) + G(t z*) W(t z*) = 0` on the segment
   `[0, z*]` with `W(0) = W(z*) = 0`, then
   `Re(z*) ∫₀¹ ‖W'(t z*)‖² dt = ∫₀¹ ‖W(t z*)‖² Re(z* G(t z*)) dt`, so
   `Re(z* G(t z*)) ≥ 0` on `(0, 1)` and `W'(t z*) ≠ 0` at some `t ∈ (0, 1)`
   imply `Re(z*) ≥ 0`;
6. Proposition `m3` for the delayed-PD pendulum `Δ(λ) = λ² + g/L + (k_d λ + k_p) exp(-τ λ)`:
   normalized integral representation `τ² Δ(λ₀ + z/τ) = z³ ∫₀¹ q_μ(t) exp(-zt) dt`
   where `μ = τ λ₀` and `q_μ(t) = (-1 - 2μ) t² + 2μ t + 1`; exact triple root
   at `λ₀ < 0` (`Δ = Δ' = Δ'' = 0`, `Δ'''(λ₀) = 2(2 + μ) τ ≠ 0`); frequency-bound
   polynomial inequality `H_μ(x, ω²) ≥ 0` for right-half-plane roots and
   `H_μ(x, ω²) < 0` for all `μ ∈ [-1, 0], x ≥ 0, ω ≥ 3` (hence `|ω| < 3 < π`);
   and strict intermediate MID dominance `∀ λ ∈ ℂ, Δ(λ) = 0 → λ ≠ λ₀ → λ.re < λ₀`
   (for all `g > 0`, `L > 0`, `0 < τ < √(2L/g)` with `τ λ₀ ≥ -1`);
7. the exact GMID quadruple root at `τ = √(2L/g)`, `λ₀ = -√(2g/L)`,
   `k_d = -exp(-2) √(2g/L)`, `k_p = -5 exp(-2) g/L`:
   `Δ = Δ' = Δ'' = Δ''' = 0` and `Δ''''(λ₀) = 4L/g ≠ 0`.

Not covered:
- `lemma:edo-F` and the resulting plug-in hypothesis in `thm:MID` are omitted
  because `eq:def-R` prints `R = -N / D` missing a factor of `z` in the
  denominator (replacing it with `R = -N / (z * D)` restores exact
  agreement with `F'' + Q F' + R F = 0`). The Kummer-type factorization
  `eq:Delta-F` and the Hille/Liouville identity `eq:proof-Hille` are stated
  directly.
- Nonlinear DDE exponential-stability theorems (semigroup / Lyapunov–Krasovskii
  consequences of spectral-abscissa dominance) for `prop:m3`; only the
  characteristic-quasipolynomial dominance `Re(λ) < λ₀` is stated.
- Uniqueness of the GMID quadruple root and `Algorithm 1` are omitted.
- The open problem of fully characterizing intermediate MID in general is not
  claimed.
-/

open MeasureTheory Polynomial Set
open scoped Matrix Matrix.Norms.L2Operator

namespace OMA.S_arxiv_2209_06757_c2

/-- Complexified characteristic matrix of a retarded delay system (matching parent). -/
noncomputable def characteristicMatrix {n : ℕ} (A₀ Aτ : Matrix (Fin n) (Fin n) ℝ)
    (τ : ℝ) (root : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A₀.map Complex.ofReal + Complex.exp (-(τ : ℂ) * root) • Aτ.map Complex.ofReal

/-- Evaluation of a real polynomial shifted into `ℂ`. -/
noncomputable def evalC (P : Polynomial ℝ) (z : ℂ) : ℂ :=
  P.eval₂ Complex.ofRealHom z

/-- Characteristic quasipolynomial `Δ(λ) = P₀(λ) + exp(-τ λ) P_τ(λ)`. -/
noncomputable def quasiPoly (P₀ Pτ : Polynomial ℝ) (τ : ℝ) (lam : ℂ) : ℂ :=
  evalC P₀ lam + Complex.exp (-(τ : ℂ) * lam) * evalC Pτ lam

/-- Integral-representation quasipolynomial in Theorem `thm:max-mult`. -/
noncomputable def integralDelta (n m : ℕ) (τ lam0 A : ℝ) (lam : ℂ) : ℂ :=
  ((τ : ℂ) ^ m * (lam - (lam0 : ℂ)) ^ (n + m) / ((m - 1).factorial : ℂ)) *
    ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (n - 1) * (1 - (A : ℂ) * (t : ℂ)) *
        Complex.exp (-(t : ℂ) * (τ : ℂ) * (lam - (lam0 : ℂ)))

/-- Confluent hypergeometric (Kummer) function `Φ(a, b, z)` for positive integers `a, b`. -/
noncomputable def kummerNat (a b : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ,
    ((a.ascFactorial k : ℕ) : ℂ) /
      (((b.ascFactorial k : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) * z ^ k

/-- Normalized pendulum characteristic quasipolynomial `Δ̃_μ(z)`. -/
noncomputable def pendNorm (μ : ℝ) (z : ℂ) : ℂ :=
  ((2 * (μ : ℂ) + 2) * z + (4 * (μ : ℂ) + 2)) * Complex.exp (-z) +
    z ^ 2 + 2 * (μ : ℂ) * z - (4 * (μ : ℂ) + 2)

/-- Frequency-bound polynomial `H_μ(x, Ω)` from eq. (polyH). -/
def pendH (μ x Ω : ℝ) : ℝ :=
  -(1 + 2 * x) * Ω ^ 2 -
    2 * x * (2 * x ^ 2 + (4 * μ + 1) * x + 4 * μ ^ 2 + 10 * μ + 4) * Ω -
    2 * x ^ 5 + (-8 * μ - 1) * x ^ 4 -
    4 * (2 * μ + 1) * (μ - 2) * x ^ 3 + 8 * (2 * μ + 1) ^ 2 * x ^ 2

theorem main :
    -- (1) Parent statement arxiv-2209.06757 verbatim (Proposition 2(1), eq. (5))
    (∀ {n : ℕ} (A₀ Aτ : Matrix (Fin n) (Fin n) ℝ)
      (τ : ℝ) (_hτ : 0 < τ) (root : ℂ)
      (hroot : ∃ v : Fin n → ℂ,
        v ≠ 0 ∧ characteristicMatrix A₀ Aτ τ root *ᵥ v = root • v),
      ‖root‖ ≤ ‖characteristicMatrix A₀ Aτ τ root‖) ∧
    -- (2) Inductive integration-by-parts identity (eq. integral-p-exp)
    (∀ (p : Polynomial ℝ) (z : ℂ), z ≠ 0 →
      ∫ t in (0 : ℝ)..1, evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          (evalC (Polynomial.derivative^[k] p) 0 -
            evalC (Polynomial.derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1)) ∧
    -- (3) Theorem max-mult and exact (n + m)-th derivative formula
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (τ lam0 : ℝ), 0 < τ →
      ∀ (P₀ Pτ : Polynomial ℝ), P₀.Monic → P₀.natDegree = n →
        (∀ k, m < k → Pτ.coeff k = 0) →
        ((∀ k < n + m, iteratedDeriv k (quasiPoly P₀ Pτ τ) (lam0 : ℂ) = 0) ↔
          ∃ A : ℝ, ∀ lam : ℂ, quasiPoly P₀ Pτ τ lam = integralDelta n m τ lam0 A lam) ∧
        (∀ A : ℝ,
          iteratedDeriv (n + m) (integralDelta n m τ lam0 A) (lam0 : ℂ) =
            ((τ : ℂ) ^ m * ((n - 1).factorial : ℂ) *
              (((n + m : ℕ) : ℂ) - (A : ℂ) * (m : ℂ))) ∧
          (iteratedDeriv (n + m) (integralDelta n m τ lam0 A) (lam0 : ℂ) = 0 ↔
            A = ((n + m : ℕ) : ℝ) / (m : ℝ)))) ∧
    -- (4) Kummer-type factorization (eq. Delta-F)
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (τ lam0 A : ℝ) (lam : ℂ),
      let z : ℂ := -(τ : ℂ) * (lam - (lam0 : ℂ))
      let α : ℂ := (1 - (A : ℂ)) * ((n - 1).factorial : ℂ) / ((n + m - 1).factorial : ℂ)
      let β : ℂ := (A : ℂ) * (n.factorial : ℂ) / ((n + m).factorial : ℂ)
      integralDelta n m τ lam0 A lam =
        (τ : ℂ) ^ m * (lam - (lam0 : ℂ)) ^ (n + m) *
          (α * kummerNat m (n + m) z + β * kummerNat m (n + m + 1) z)) ∧
    -- (5) Hille/Liouville half-plane identity (eq. proof-Hille)
    (∀ (W W' W'' G : ℂ → ℂ) (z : ℂ),
      W 0 = 0 → W z = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => W ((s : ℂ) * z)) (z * W' ((t : ℂ) * z)) t ∧
        HasDerivAt (fun s : ℝ => W' ((s : ℂ) * z)) (z * W'' ((t : ℂ) * z)) t ∧
        W'' ((t : ℂ) * z) + G ((t : ℂ) * z) * W ((t : ℂ) * z) = 0) →
      ContinuousOn (fun t : ℝ => W' ((t : ℂ) * z)) (Icc 0 1) →
      ContinuousOn (fun t : ℝ => W ((t : ℂ) * z)) (Icc 0 1) →
      ContinuousOn (fun t : ℝ => G ((t : ℂ) * z)) (Icc 0 1) →
      z.re * (∫ t in (0 : ℝ)..1, ‖W' ((t : ℂ) * z)‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re ∧
      ((∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (z * G ((t : ℂ) * z)).re) →
        (∃ t ∈ Ioo (0 : ℝ) 1, W' ((t : ℂ) * z) ≠ 0) →
        0 ≤ z.re)) ∧
    -- (6) Proposition m3 (delayed-PD pendulum triple root, freq bound, strict MID dominance)
    (∀ (g L τ : ℝ), 0 < g → 0 < L → 0 < τ → τ < Real.sqrt (2 * L / g) →
      let lam0 : ℝ := (-2 + Real.sqrt (-(g * τ ^ 2 / L) + 2)) / τ
      let μ : ℝ := τ * lam0
      let kd : ℝ := 2 * (μ + 1) * Real.exp μ / τ
      let kp : ℝ := 2 * (5 * L * μ + g * τ ^ 2 + 3 * L) * Real.exp μ / (τ ^ 2 * L)
      let Δ : ℂ → ℂ := fun lam =>
        lam ^ 2 + ((g / L : ℝ) : ℂ) + ((kd : ℂ) * lam + (kp : ℂ)) * Complex.exp (-(τ : ℂ) * lam)
      (-1 ≤ lam0 * τ) →
      (-1 ≤ μ ∧ μ < -2 + Real.sqrt 2 ∧ lam0 < 0) ∧
      (∀ z : ℂ,
        (τ : ℂ) ^ 2 * Δ ((lam0 : ℂ) + z / (τ : ℂ)) = pendNorm μ z ∧
        pendNorm μ z =
          z ^ 3 * ∫ t in (0 : ℝ)..1,
            (((-1 - 2 * μ) * t ^ 2 + 2 * μ * t + 1 : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) ∧
      (∀ k < 3, iteratedDeriv k Δ (lam0 : ℂ) = 0) ∧
      iteratedDeriv 3 Δ (lam0 : ℂ) = ((2 * (2 + μ) * τ : ℝ) : ℂ) ∧
      iteratedDeriv 3 Δ (lam0 : ℂ) ≠ 0 ∧
      (∀ μ' ∈ Icc (-1 : ℝ) 0, ∀ x ω : ℝ, 0 ≤ x →
        (pendNorm μ' ⟨x, ω⟩ = 0 → 0 ≤ pendH μ' x (ω ^ 2)) ∧
        (3 ≤ |ω| → pendH μ' x (ω ^ 2) < 0)) ∧
      (∀ lam : ℂ, Δ lam = 0 → lam ≠ (lam0 : ℂ) → lam.re < lam0)) ∧
    -- (7) GMID quadruple root for the delayed-PD pendulum
    (∀ (g L : ℝ), 0 < g → 0 < L →
      let τ : ℝ := Real.sqrt (2 * L / g)
      let lam0 : ℝ := -Real.sqrt (2 * g / L)
      let kd : ℝ := -Real.exp (-2) * Real.sqrt (2 * g / L)
      let kp : ℝ := -5 * Real.exp (-2) * g / L
      let Δ : ℂ → ℂ := fun lam =>
        lam ^ 2 + ((g / L : ℝ) : ℂ) + ((kd : ℂ) * lam + (kp : ℂ)) * Complex.exp (-(τ : ℂ) * lam)
      (∀ k < 4, iteratedDeriv k Δ (lam0 : ℂ) = 0) ∧
      iteratedDeriv 4 Δ (lam0 : ℂ) = ((4 * L / g : ℝ) : ℂ) ∧
      iteratedDeriv 4 Δ (lam0 : ℂ) ≠ 0) := by
  sorry

end OMA.S_arxiv_2209_06757_c2
