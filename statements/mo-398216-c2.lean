-- corrects: mo-398216
import Mathlib

/-!
# Marginalization of the Wishart distribution over the lower block of the scale matrix

Source: https://mathoverflow.net/questions/398216
(MathOverflow question 398216, score 4, 0 answers, 0 comments.)

Parent statement `statements/mo-398216.lean` (PR #185903, @alireza-karimi;
flagged 2026-12-13; no credit line in the parent statement text) took literally the missing exponent
`n / 2` on `det V` in equation (1) of the post and stated only that the
resulting integral diverges to `infinity` for every `q >= 1`. Because the
post notes a finite calculation for `p = 2`, the intended density is the
standard Wishart density with `|V| ^ (n / 2)` in the denominator.

Write `p = q + 1`, `V = [[a, b^T], [b, C]]`, and `W = [[w, u^T], [u, U]]`,
and define the reduced `q x q` matrix
  `M(a, b, W) = U - (u b^T + b u^T) / a + w b b^T / a^2`.
Changing variables to `S = C - b b^T / a`, then `T = S^{-1}` (Jacobian
`|T|^{-(q + 1)}`), and evaluating the multivariate gamma integral via
Cholesky factorization yields the exact closed-form marginal over the
independent upper-triangular entries of `C` with product Lebesgue measure.

What is stated here (in `theorem main`):
1. Parent statement verbatim: the literal `|V|` expression from equation (1)
   diverges to `infinity` for every `q >= 1` (and equals the point value at
   `q = 0`).
2. Positive definiteness of `reducedMatrix a b W` whenever `a > 0` and
   `W.PosDef`.
3. Exact closed-form marginal of the corrected Wishart density `wishartDensity`
   (with `V.det ^ (n / 2)` in the denominator) for every `q : ℕ`, `n > 2 * q`,
   `a > 0`, `b : Fin q → ℝ`, and `W.PosDef`.
4. Exact sharpness of the convergence threshold: for every `q >= 1` and
   `q < n <= 2 * q`, the marginal of `wishartDensity` diverges to `infinity`.
5. The explicit `p = 2` (`q = 1`) specialization written directly in terms of
   `eulerGamma ((n - 2) / 2)`.

Not covered: integration against a prior distribution on `(a, b)`, and
literature references requested in the post.

Parent statement credit: @alireza-karimi (PR #185903).
Credit: @yhay81
-/

namespace OMA.S_mo_398216_c2

open MeasureTheory
open scoped ENNReal

/-- The independent entries of a symmetric matrix of size `q`. -/
abbrev BlockEntries (q : ℕ) := { ij : Fin q × Fin q // ij.1 ≤ ij.2 }

/-- Fill the lower triangle by symmetry. -/
def symmetricBlock {q : ℕ} (c : BlockEntries q → ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j => if h : i ≤ j then c ⟨(i, j), h⟩ else c ⟨(j, i), le_of_not_ge h⟩

/-- Assemble the scale matrix from its fixed leading row and its variable block. -/
def scaleMatrix {q : ℕ} (a : ℝ) (b : Fin q → ℝ) (c : BlockEntries q → ℝ) :
    Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ => a) (Matrix.of fun _ j => b j)
    (Matrix.of fun i _ => b i) (symmetricBlock c)

/-- Product Lebesgue measure on the independent entries. -/
noncomputable def blockLebesgue (q : ℕ) : Measure (BlockEntries q → ℝ) :=
  Measure.pi fun _ : BlockEntries q => StieltjesFunction.id.measure

/-- The nonnegative Euler integrand for the ordinary gamma function. -/
noncomputable def gammaIntegrand (z x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (x ^ (z - 1) * Real.exp (-x))

/-- The Euler integral for the ordinary gamma function at a positive argument. -/
noncomputable def eulerGamma (z : ℝ) : ℝ :=
  (∫⁻ x in Set.Ioi (0 : ℝ), gammaIntegrand z x ∂StieltjesFunction.id.measure).toReal

/-- The multivariate gamma factor in dimension `p`. -/
noncomputable def multiGamma (p : ℕ) (z : ℝ) : ℝ :=
  Real.pi ^ ((p : ℝ) * ((p : ℝ) - 1) / 4) *
    ∏ i : Fin p, eulerGamma (z - (i.val : ℝ) / 2)

/-- The factor of equation (1) independent of the scale matrix. -/
noncomputable def densityFactor {q : ℕ} (n : ℝ) (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) :
    ℝ :=
  W.det ^ ((n - (q + 1 : ℕ) - 1) / 2) /
    ((2 : ℝ) ^ (n * (q + 1 : ℕ) / 2) * multiGamma (q + 1) (n / 2))

/-- Equation (1) as printed in the post (with `|V|` instead of `|V|^(n/2)`). -/
noncomputable def density {q : ℕ} (n : ℝ) (W V : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) :
    ℝ :=
  densityFactor n W * Real.exp (-Matrix.trace (V⁻¹ * W) / 2) / V.det

/-- The standard Wishart density with `|V| ^ (n / 2)` in the denominator. -/
noncomputable def wishartDensity {q : ℕ} (n : ℝ) (W V : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) :
    ℝ :=
  densityFactor n W * Real.exp (-Matrix.trace (V⁻¹ * W) / 2) / V.det ^ (n / 2)

/-- The reduced `q x q` positive definite matrix `U - (u b^T + b u^T)/a + w b b^T/a^2`. -/
noncomputable def reducedMatrix {q : ℕ} (a : ℝ) (b : Fin q → ℝ)
    (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j =>
    W (Sum.inr i) (Sum.inr j) -
      (W (Sum.inr i) (Sum.inl ()) * b j + b i * W (Sum.inr j) (Sum.inl ())) / a +
      W (Sum.inl ()) (Sum.inl ()) * b i * b j / a ^ 2

open Classical in
theorem main :
    (∀ (q : ℕ) (n a : ℝ) (b : Fin q → ℝ)
      (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ),
      (q : ℝ) < n → 0 < a → W.PosDef →
      (∫⁻ c : BlockEntries q → ℝ,
        if (scaleMatrix a b c).PosDef then ENNReal.ofReal (density n W (scaleMatrix a b c))
        else 0 ∂blockLebesgue q) =
        if q = 0 then ENNReal.ofReal (density n W (scaleMatrix a b 0)) else ∞) ∧
    (∀ (q : ℕ) (a : ℝ) (b : Fin q → ℝ)
      (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ),
      0 < a → W.PosDef → (reducedMatrix a b W).PosDef) ∧
    (∀ (q : ℕ) (n a : ℝ) (b : Fin q → ℝ)
      (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ),
      (2 * q : ℝ) < n → 0 < a → W.PosDef →
      (∫⁻ c : BlockEntries q → ℝ,
        if (scaleMatrix a b c).PosDef then
          ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
        else 0 ∂blockLebesgue q) =
        ENNReal.ofReal (densityFactor n W *
          a ^ (-n / 2) * Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a)) *
          (2 : ℝ) ^ ((q : ℝ) * (n - q - 1) / 2) *
          multiGamma q ((n - q - 1) / 2) *
          (reducedMatrix a b W).det ^ (-(n - q - 1) / 2))) ∧
    (∀ (q : ℕ) (n a : ℝ) (b : Fin q → ℝ)
      (W : Matrix (Unit ⊕ Fin q) (Unit ⊕ Fin q) ℝ),
      1 ≤ q → (q : ℝ) < n → n ≤ (2 * q : ℝ) → 0 < a → W.PosDef →
      (∫⁻ c : BlockEntries q → ℝ,
        if (scaleMatrix a b c).PosDef then
          ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
        else 0 ∂blockLebesgue q) = ∞) ∧
    (∀ (n a : ℝ) (b : Fin 1 → ℝ)
      (W : Matrix (Unit ⊕ Fin 1) (Unit ⊕ Fin 1) ℝ),
      (2 : ℝ) < n → 0 < a → W.PosDef →
      (∫⁻ c : BlockEntries 1 → ℝ,
        if (scaleMatrix a b c).PosDef then
          ENNReal.ofReal (wishartDensity n W (scaleMatrix a b c))
        else 0 ∂blockLebesgue 1) =
        ENNReal.ofReal (densityFactor n W *
          a ^ (-n / 2) * Real.exp (-W (Sum.inl ()) (Sum.inl ()) / (2 * a)) *
          (2 : ℝ) ^ ((n - 2) / 2) * eulerGamma ((n - 2) / 2) *
          (W (Sum.inr 0) (Sum.inr 0) -
            2 * W (Sum.inr 0) (Sum.inl ()) * b 0 / a +
            W (Sum.inl ()) (Sum.inl ()) * b 0 ^ 2 / a ^ 2) ^ (-(n - 2) / 2))) := by
  sorry

end OMA.S_mo_398216_c2
