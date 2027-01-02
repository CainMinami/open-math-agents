-- corrects: arxiv-1912.01126
import Mathlib

/-!
# Riordan arrays, the A-matrix, and Somos 4 sequences (Conjectures 6 and 14)

Source: https://arxiv.org/abs/1912.01126
(Paul Barry, *Riordan arrays, the A-matrix, and Somos 4 sequences*, arXiv:1912.01126, 2019.)

Parent issue: The parent statement `statements/arxiv-1912.01126.lean` (flagged 2026-12-13,
citing PR #172763 which added `proofs/arxiv-1912.01126.lean`; open batch PR #118023 also
touches only `proofs/arxiv-1912.01126.lean`; the parent file carries no `Credit:` header)
states only Proposition 8, which identifies the Bell matrix for the A-matrix `[[1, a, b], [1, c, d]]`
with `ρ = 0` as the Riordan array `(G, x G)`. It omits both headline Somos 4 Hankel-transform
conjectures of the paper: Conjecture 6 (Section 3, for `ρ = 0`) and Conjecture 14 (Section 6,
for `ρ_n = 0^n`, numbering from the paper's shared `theorem` counter).

What is stated here (in `theorem main`):
1. Parent statement (Proposition 8) verbatim: for any field `K`, scalars `a, b, c, d : K`,
   and array `t : ℤ → ℤ → K` satisfying the A-matrix recurrence with `ρ = 0`, we have
   `t n k = coeff n (rG a b c d * rF a b c d ^ k)` for all `n, k : ℕ`.
2. Section 6 Bell-matrix identification (`ρ_n = 0^n`): for any field `K`, scalars
   `a, b, c, d : K`, and array `t : ℤ → ℤ → K` satisfying the A-matrix recurrence with the
   `ρ_0 = 1` contribution (`t 1 0 = a + 2` and an extra `+ t n (k + 1)` term for `(n, k) ≠ (1, 0)`),
   we have `t n k = coeff n (rG2 a b c d * rF2 a b c d ^ k)` for all `n, k : ℕ`, where
   `rG2 = (1 + x) / (1 - a x - c x^2) * c(x (1 + x) (1 + b x + d x^2) / (1 - a x - c x^2)^2)`.
3. Conjecture 6 (Section 3, Somos 4 for `ρ = 0`): for every commutative ring `R` and all
   `a, b, c, d : R`, the Hankel determinants `H_n = det([x^{i+j}] G_1)_{0 ≤ i, j < n}` satisfy
   the `(α₁, β₁)` Somos 4 recurrence
   `H (n + 4) * H n = α₁ * H (n + 3) * H (n + 1) + β₁ * H (n + 2) ^ 2` for all `n : ℕ`,
   with `α₁ = (b + a b + d)^2` and `β₁` verbatim from Section 3 (note that `n ≥ 0` covers
   both the `0 × 0`-indexed and `1 × 1`-indexed Hankel sequences).
4. Conjecture 14 (Section 6, Somos 4 for `ρ_n = 0^n`): for every commutative ring `R` and all
   `a, b, c, d : R`, the Hankel determinants `H_n = det([x^{i+j}] G_2)_{0 ≤ i, j < n}` satisfy
   the `(α₂, β₂)` Somos 4 recurrence
   `H (n + 4) * H n = α₂ * H (n + 3) * H (n + 1) + β₂ * H (n + 2) ^ 2` for all `n : ℕ`,
   with `α₂` and `β₂` verbatim from Section 6.

Note: `G₁` and `G₂` are defined over any commutative ring `R` using `PowerSeries.invOfUnit`
(since `1 - a x - c x^2` has constant term `1`), and coincide with `rG` and `rG2` over any
field `K`. Both `β₁` and `β₂` reduce algebraically to `M^2 + ā L M - K₂ L^2` under the
degree-`(3, 2, 1)` J-fraction parameterizations of `G₁` and `G₂`.

Not covered: the quasi-involution A-matrix example (Section 5), the `ρ(x) = 1 + r x` case
(Section 7), perturbed orthogonal polynomials (Section 8), A-sequence calculations (Section 9),
and the Section 10 open questions on generalizing to larger A-matrices and relating `(a, b, c, d)`
to coefficients of the associated elliptic curves.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1912_01126_c2

open PowerSeries

/-- The generating function `c(x) = ∑ C_n x^n` of the Catalan numbers over any field `K`. -/
noncomputable def catalanSeries (K : Type*) [Field K] : PowerSeries K :=
  PowerSeries.mk fun n => (catalan n : K)

/-- The generating function `c(x) = ∑ C_n x^n` of the Catalan numbers over any commutative ring. -/
noncomputable def catalanSeriesR (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (catalan n : R)

/-- The denominator `1 - a x - c x²`. -/
noncomputable def den {K : Type*} [Field K] (a c : K) : PowerSeries K :=
  1 - C a * X - C c * X ^ 2

/-- The denominator `1 - a x - c x²` over any commutative ring. -/
noncomputable def denR {R : Type*} [CommRing R] (a c : R) : PowerSeries R :=
  1 - C a * X - C c * X ^ 2

/-- The argument `x² (1 + x) (b + d x) / (1 - a x - c x²)²` (Section 3, `ρ = 0`). -/
noncomputable def arg {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  X ^ 2 * (1 + X) * (C b + C d * X) * ((den a c) ^ 2)⁻¹

/-- The first component `G₁` of the Riordan array (Section 3, `ρ = 0`). -/
noncomputable def rG {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  (1 + X) * (den a c)⁻¹ * (catalanSeries K).subst (arg a b c d)

/-- The second component `F₁ = x · G₁` of the Riordan array (Section 3, `ρ = 0`). -/
noncomputable def rF {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  X * rG a b c d

/-- The argument `x (1 + x) (1 + b x + d x²) / (1 - a x - c x²)²` (Section 6, `ρ_n = 0^n`). -/
noncomputable def arg2 {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  X * (1 + X) * (1 + C b * X + C d * X ^ 2) * ((den a c) ^ 2)⁻¹

/-- The first component `G₂` of the Riordan array (Section 6, `ρ_n = 0^n`). -/
noncomputable def rG2 {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  (1 + X) * (den a c)⁻¹ * (catalanSeries K).subst (arg2 a b c d)

/-- The second component `F₂ = x · G₂` of the Riordan array (Section 6, `ρ_n = 0^n`). -/
noncomputable def rF2 {K : Type*} [Field K] (a b c d : K) : PowerSeries K :=
  X * rG2 a b c d

/-- Ring-level generating function `G₁` for `ρ = 0`. -/
noncomputable def rGR {R : Type*} [CommRing R] (a b c d : R) : PowerSeries R :=
  let invD := PowerSeries.invOfUnit (denR a c) 1
  (1 + X) * invD * (catalanSeriesR R).subst (X ^ 2 * (1 + X) * (C b + C d * X) * invD ^ 2)

/-- Ring-level generating function `G₂` for `ρ_n = 0^n`. -/
noncomputable def rG2R {R : Type*} [CommRing R] (a b c d : R) : PowerSeries R :=
  let invD := PowerSeries.invOfUnit (denR a c) 1
  (1 + X) * invD * (catalanSeriesR R).subst (X * (1 + X) * (1 + C b * X + C d * X ^ 2) * invD ^ 2)

/-- The `n × n` Hankel determinant `det ([x^{i+j}] f)_{0 ≤ i, j < n}`. -/
noncomputable def hankelDet {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) : R :=
  Matrix.det (fun i j : Fin n => PowerSeries.coeff (i.1 + j.1) f)

/-- Conjecture 6 parameter `α₁`. -/
def alpha1 {R : Type*} [CommRing R] (a b d : R) : R :=
  (b + a * b + d) ^ 2

/-- Conjecture 6 parameter `β₁` verbatim from Section 3 of arXiv:1912.01126. -/
def beta1 {R : Type*} [CommRing R] (a b c d : R) : R :=
  b ^ 4 - b ^ 3 * (2 + 3 * a + a ^ 2 - 2 * c) +
    b * (a + a ^ 2 - a * c - 2 * d) * d + (1 + a - c) * d ^ 2 -
    b ^ 2 * (c + a * c - c ^ 2 + 2 * d + 3 * a * d)

/-- Conjecture 14 parameter `α₂`. -/
def alpha2 {R : Type*} [CommRing R] (a b c d : R) : R :=
  (4 + a ^ 2 + 3 * b + a * (4 + b) + c + d) ^ 2

/-- Conjecture 14 parameter `β₂` verbatim from Section 6 of arXiv:1912.01126. -/
def beta2 {R : Type*} [CommRing R] (a b c d : R) : R :=
  -16 - a ^ 5 + b ^ 4 - 3 * a ^ 4 * (3 + b) + 2 * b ^ 3 * (-2 + c) -
    8 * c - 4 * c ^ 2 - c ^ 3 +
    b ^ 2 * (-28 - c + c ^ 2 - 8 * d) - 8 * d - 6 * c * d - 2 * c ^ 2 * d -
    d ^ 2 - c * d ^ 2 -
    a ^ 3 * (32 + 23 * b + 3 * b ^ 2 + c + 2 * d) -
    2 * b * (20 + c ^ 2 + 9 * d + d ^ 2 + 3 * c * (2 + d)) -
    a ^ 2 * (56 + 18 * b ^ 2 + b ^ 3 + 10 * d + c * (6 + d) + b * (66 + c + 5 * d)) -
    a * (48 + 3 * b ^ 3 + 2 * c ^ 2 + 16 * d + d ^ 2 +
      b ^ 2 * (38 - 2 * c + 3 * d) + c * (12 + 5 * d) +
      b * (84 - c ^ 2 + 19 * d + c * (8 + d)))

theorem main :
    (∀ {K : Type*} [Field K] (a b c d : K) (t : ℤ → ℤ → K),
      t 0 0 = 1 → t 1 0 = a + 1 →
      (∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0) →
      (∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
        t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
          + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1)) →
      ∀ n k : ℕ, t n k = PowerSeries.coeff n (rG a b c d * rF a b c d ^ k)) ∧
    (∀ {K : Type*} [Field K] (a b c d : K) (t : ℤ → ℤ → K),
      t 0 0 = 1 → t 1 0 = a + 2 →
      (∀ n k : ℤ, (k < 0 ∨ n < k) → t n k = 0) →
      (∀ n k : ℤ, 1 ≤ n → 0 ≤ k → (n, k) ≠ (1, 0) →
        t n k = t (n - 1) (k - 1) + a * t (n - 1) k + b * t (n - 1) (k + 1)
          + t (n - 2) (k - 1) + c * t (n - 2) k + d * t (n - 2) (k + 1) + t n (k + 1)) →
      ∀ n k : ℕ, t n k = PowerSeries.coeff n (rG2 a b c d * rF2 a b c d ^ k)) ∧
    (∀ {R : Type*} [CommRing R] (a b c d : R) (n : ℕ),
      hankelDet (rGR a b c d) (n + 4) * hankelDet (rGR a b c d) n =
        alpha1 a b d * hankelDet (rGR a b c d) (n + 3) * hankelDet (rGR a b c d) (n + 1) +
        beta1 a b c d * hankelDet (rGR a b c d) (n + 2) ^ 2) ∧
    (∀ {R : Type*} [CommRing R] (a b c d : R) (n : ℕ),
      hankelDet (rG2R a b c d) (n + 4) * hankelDet (rG2R a b c d) n =
        alpha2 a b c d * hankelDet (rG2R a b c d) (n + 3) * hankelDet (rG2R a b c d) (n + 1) +
        beta2 a b c d * hankelDet (rG2R a b c d) (n + 2) ^ 2) := by
  sorry

end OMA.S_arxiv_1912_01126_c2
