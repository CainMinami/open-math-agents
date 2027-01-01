-- corrects: mo-349206
import Mathlib

/-!
# Structural characterizations of the diagonal rank-one discrete Lyapunov equation

MathOverflow 349206 (score 3, 2 answers, 10 question comments) asks how to characterize
the pairs `(A, b)` of real `n × n` matrices and column vectors for which the discrete-time
Lyapunov equation `Aᵀ P A - P = b bᵀ` admits a positive definite diagonal solution `P ≻ 0`.

The parent formalization `mo-349206` (flagged in the 2026-11-30 night audit as a bare
restatement) gives only the finitely generated nonnegative cone formulation of diagonal
LP feasibility. This corrected edition preserves that cone test verbatim and adds
structural, dual, spectral, orthogonal/Lorentz-embedding, uniqueness, and low-dimensional
characterizations drawn from the question and both answers:

1. **Parent cone test (`mo-349206` verbatim):** `(A, b) ∈ S` iff the negative sum of the
   generators `Aᵀ Eᵢ A - Eᵢ` and `-b bᵀ` lies in their nonnegative cone.
2. **Stiemke/Farkas dual certificate:** `(A, b) ∉ S` iff there is a symmetric matrix `Y`
   with `(A Y Aᵀ - Y)ᵢᵢ ≥ 0` for all `i`, `bᵀ Y b ≤ 0`, and at least one inequality strict.
3. **Energy, invertibility, determinant, spectral, and singular-value structure:** for any
   positive diagonal solution `P = diag(p)` with `M = P^{1/2} A P^{-1/2}` and
   `u = P^{-1/2} b`, the quadratic energy satisfies `‖P^{1/2} A x‖² - ‖P^{1/2} x‖² = (bᵀ x)²`,
   `Mᵀ M = I + u uᵀ`, `A` is invertible with `(det A)² = 1 + ∑ bᵢ² / pᵢ ≥ 1` (strict iff
   `b ≠ 0`), `(Mᵀ M).charpoly = (X - 1)^(n-1) (X - (1 + ∑ bᵢ² / pᵢ))` for `n ≥ 1`, every
   complex eigenvalue `μ` of `A` satisfies `‖μ‖ ≥ 1`, and `‖μ‖ > 1` whenever `(A, b)` is
   observable over `ℂ`. Conversely, for a fixed `P = diag(p) ≻ 0`, there exists `b` solving
   `Aᵀ P A - P = b bᵀ` iff `M` satisfies `Mᵀ M ⪰ I` and that rank-one characteristic
   polynomial (`IsRankOneAboveIso M`).
4. **Direct `diag(P, -1)` embedding:** `Aᵀ P A - P = b bᵀ` holds iff `[[Aᵀ, b], [c, d]]`
   preserves `diag(P, -1)` for some `c, d`.
5. **Inverse duality and the Stein dual (score-1 answer):** `(A, b) ∈ S` iff `det A ≠ 0`
   and `((A⁻¹)ᵀ, (A⁻¹)ᵀ b)` solves the Stein dual `Ã P Ãᵀ + b̃ b̃ᵀ = P` with a positive
   diagonal `P`. For any positive diagonal `P`, `A P Aᵀ + b bᵀ = P` holds iff
   `[[A, b], [c, d]]` preserves `diag(P, 1)` for some `c, d`, equivalently iff
   `diag(P^{-1/2}, 1) [[A, b], [c, d]] diag(P^{1/2}, 1)` is orthogonal (`Q Qᵀ = I`). It
   implies `M Mᵀ = I - v vᵀ` for `M = P^{-1/2} A P^{1/2}`, `v = P^{-1/2} b`,
   `∑ bᵢ² / pᵢ ≤ 1`, `(det A)² = 1 - ∑ bᵢ² / pᵢ`, and
   `(M Mᵀ).charpoly = (X - 1)^(n-1) (X - (1 - ∑ bᵢ² / pᵢ))` for `n ≥ 1`, so `M` (not `A`
   itself, and with `≤ 1` rather than strict `< 1` when `b = 0`) has at least `n - 1`
   singular values equal to `1` and the remaining one equal to `√(1 - ∑ bᵢ² / pᵢ)`.
   Conversely, for fixed `P ≻ 0`, such a `b` exists iff `IsRankOneBelowIso M`.
6. **Lyapunov operator symmetry, uniqueness, and positivity (score-2 answer):** the map
   `φ_A(X) = Aᵀ X A - X` preserves symmetric matrices; if no two complex eigenvalues `μ, ν`
   of `A` satisfy `μ ν = 1`, then `φ_A` is bijective and `φ_A⁻¹` preserves symmetric
   matrices. If every complex eigenvalue of `A` satisfies `‖μ‖ > 1`, then `φ_A(P) = b bᵀ`
   has a unique symmetric solution `P`, this `P` is positive semidefinite, and `P` is
   positive definite iff `(A, b)` is observable over `ℂ` (in particular, for `b = 0` and
   `n ≥ 1`, `P = 0`, sharpening the score-2 answer's remark about `|λᵢ| > 1`). For `b = 0`,
   `(A, 0) ∈ S` iff `P^{1/2} A P^{-1/2}` is orthogonal for some positive diagonal `P`.
7. **Exact low-dimensional characterizations:** complete closed-form characterization for
   `n = 1`, the exact three-equation characterization for all `n = 2`, and the explicit
   Cramer discriminant/compatibility characterization whenever
   `(a² - 1)(e² - 1) - c² d² ≠ 0`.

Note: this file states the theorem (`theorem main : ... := by sorry`).

Not covered: the omitted display formula for `n = 2`, `b = [88, -72]ᵀ` in the score-2
answer (absent from the cached answer text), explicit quantifier-elimination formulas for
`n ≥ 3`, and the general statement of Fiedler (1996), Theorem 2.1 for arbitrary
submatrices of orthogonal matrices (only the rank-one `M = P^{-1/2} A P^{1/2}` case is
stated here).

Source: https://mathoverflow.net/questions/349206
Parent formalization: `mo-349206` by @marcusbuffett.
Credit: @marcusbuffett, @yhay81
-/

namespace OMA.S_mo_349206_c2

open Matrix Polynomial
open scoped NNReal

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def generator {n : ℕ} (A : Sq n) (b : Fin n → ℝ) : Option (Fin n) → Sq n
  | none => -Matrix.vecMulVec b b
  | some i => let E := Matrix.diagonal (Pi.single i (1 : ℝ))
              A.transpose * E * A - E

/-- Membership in `S`: there exists a positive diagonal matrix `P = diag(p)` solving
`Aᵀ P A - P = b bᵀ`. -/
def InS (n : ℕ) (A : Sq n) (b : Fin n → ℝ) : Prop :=
  ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧
    A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b

/-- Membership in the dual Stein set: there exists a positive diagonal matrix `P = diag(p)`
solving `A P Aᵀ + b bᵀ = P`. -/
def InSDual (n : ℕ) (A : Sq n) (b : Fin n → ℝ) : Prop :=
  ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧
    A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p

/-- `μ ∈ ℂ` is a complex eigenvalue of the real matrix `A`. -/
def IsComplexEig {n : ℕ} (A : Sq n) (μ : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ A.map Complex.ofReal *ᵥ v = μ • v

/-- `(A, b)` is observable over `ℂ`: no nonzero complex eigenvector of `A` is orthogonal
to `b`. -/
def IsObservable {n : ℕ} (A : Sq n) (b : Fin n → ℝ) : Prop :=
  ∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → A.map Complex.ofReal *ᵥ v = μ • v →
    (fun i => (b i : ℂ)) ⬝ᵥ v ≠ 0

/-- The Lyapunov operator `φ_A(X) = Aᵀ X A - X`. -/
def lyapOp {n : ℕ} (A : Sq n) : Sq n →ₗ[ℝ] Sq n where
  toFun X := A.transpose * X * A - X
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_sub]

/-- Block matrix `[[A, b], [c, d]]` indexed by `Fin n ⊕ Unit`. -/
def augBlock {n : ℕ} (A : Sq n) (b c : Fin n → ℝ) (d : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit b) (Matrix.replicateRow Unit c)
    (fun _ _ => d)

/-- Block diagonal matrix `diag(p, σ)` indexed by `Fin n ⊕ Unit`. -/
def diagExt {n : ℕ} (p : Fin n → ℝ) (σ : ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.diagonal (Sum.elim p (fun _ => σ))

/-- Rank-one-above-isometry spectral condition: `Mᵀ M ⪰ I` and `M` has `n - 1` singular
values equal to `1` and the remaining one equal to `|det M| ≥ 1`. -/
def IsRankOneAboveIso {n : ℕ} (M : Sq n) : Prop :=
  (M.transpose * M - 1).PosSemidef ∧
    (0 < n → (M.transpose * M).charpoly =
      (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (M.det ^ 2)))

/-- Rank-one-below-coisometry spectral condition: `M Mᵀ ⪯ I` and `M` has `n - 1` singular
values equal to `1` and the remaining one equal to `|det M| ≤ 1`. -/
def IsRankOneBelowIso {n : ℕ} (M : Sq n) : Prop :=
  (1 - M * M.transpose).PosSemidef ∧
    (0 < n → (M * M.transpose).charpoly =
      (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (M.det ^ 2)))

theorem main :
    (∀ (n : ℕ) (A : Sq n) (b : Fin n → ℝ),
      InS n A b ↔ -(∑ i, generator A b i) ∈ Submodule.span ℝ≥0 (Set.range (generator A b))) ∧
    (∀ (n : ℕ) (A : Sq n) (b : Fin n → ℝ),
      ¬ InS n A b ↔
        ∃ Y : Sq n, Y.IsSymm ∧
          (∀ i, 0 ≤ (A * Y * A.transpose - Y) i i) ∧
          b ⬝ᵥ (Y *ᵥ b) ≤ 0 ∧
          ((∃ i, 0 < (A * Y * A.transpose - Y) i i) ∨ b ⬝ᵥ (Y *ᵥ b) < 0)) ∧
    (∀ (n : ℕ) (A : Sq n) (b p : Fin n → ℝ),
      (∀ i, 0 < p i) →
      A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b →
      let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
      let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
      let M := Dhalf * A * Dinv
      let u := fun i => b i / Real.sqrt (p i)
      let s := ∑ i, b i ^ 2 / p i
      (∀ x : Fin n → ℝ,
        (A *ᵥ x) ⬝ᵥ (Matrix.diagonal p *ᵥ (A *ᵥ x)) - x ⬝ᵥ (Matrix.diagonal p *ᵥ x) =
          (b ⬝ᵥ x) ^ 2) ∧
      M.transpose * M = 1 + Matrix.vecMulVec u u ∧
      IsUnit A.det ∧
      A.det ^ 2 = 1 + s ∧
      1 ≤ A.det ^ 2 ∧
      (1 < A.det ^ 2 ↔ b ≠ 0) ∧
      (0 < n → (M.transpose * M).charpoly =
        (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 + s))) ∧
      (∀ μ : ℂ, IsComplexEig A μ → 1 ≤ ‖μ‖) ∧
      (IsObservable A b → ∀ μ : ℂ, IsComplexEig A μ → 1 < ‖μ‖)) ∧
    (∀ (n : ℕ) (A : Sq n) (p : Fin n → ℝ),
      (∀ i, 0 < p i) →
      ((∃ b : Fin n → ℝ,
          A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) ↔
        IsRankOneAboveIso
          (Matrix.diagonal (fun i => Real.sqrt (p i)) * A *
            Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)))) ∧
    (∀ (n : ℕ) (A : Sq n) (b p : Fin n → ℝ),
      (∀ i, 0 < p i) →
      ((A.transpose * Matrix.diagonal p * A - Matrix.diagonal p = Matrix.vecMulVec b b) ↔
        ∃ (c : Fin n → ℝ) (d : ℝ),
          augBlock A.transpose b c d * diagExt p (-1) * (augBlock A.transpose b c d).transpose =
            diagExt p (-1))) ∧
    (∀ (n : ℕ) (A : Sq n) (b : Fin n → ℝ),
      InS n A b ↔ IsUnit A.det ∧ InSDual n A⁻¹.transpose (A⁻¹.transpose *ᵥ b)) ∧
    (∀ (n : ℕ) (A : Sq n) (b p : Fin n → ℝ),
      (∀ i, 0 < p i) →
      ((A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
        ∃ (c : Fin n → ℝ) (d : ℝ),
          augBlock A b c d * diagExt p 1 * (augBlock A b c d).transpose = diagExt p 1) ∧
      ((A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
        ∃ (c : Fin n → ℝ) (d : ℝ),
          let D := diagExt (fun i => Real.sqrt (p i)) 1
          let Q := D⁻¹ * augBlock A b c d * D
          Q * Q.transpose = 1)) ∧
    (∀ (n : ℕ) (A : Sq n) (b p : Fin n → ℝ),
      (∀ i, 0 < p i) →
      A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p →
      let Dhalf := Matrix.diagonal (fun i => Real.sqrt (p i))
      let Dinv := Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
      let M := Dinv * A * Dhalf
      let v := fun i => b i / Real.sqrt (p i)
      let s := ∑ i, b i ^ 2 / p i
      M * M.transpose = 1 - Matrix.vecMulVec v v ∧
      s ≤ 1 ∧
      A.det ^ 2 = 1 - s ∧
      (A.det ^ 2 < 1 ↔ b ≠ 0) ∧
      (0 < n → (M * M.transpose).charpoly =
        (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C (1 - s)))) ∧
    (∀ (n : ℕ) (A : Sq n) (p : Fin n → ℝ),
      (∀ i, 0 < p i) →
      ((∃ b : Fin n → ℝ,
          A * Matrix.diagonal p * A.transpose + Matrix.vecMulVec b b = Matrix.diagonal p) ↔
        IsRankOneBelowIso
          (Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹) * A *
            Matrix.diagonal (fun i => Real.sqrt (p i))))) ∧
    (∀ (n : ℕ) (A : Sq n),
      (∀ X : Sq n, X.IsSymm → (lyapOp A X).IsSymm) ∧
      ((∀ μ ν : ℂ, IsComplexEig A μ → IsComplexEig A ν → μ * ν ≠ 1) →
        Function.Bijective (lyapOp A) ∧
          (∀ X : Sq n, (lyapOp A X).IsSymm → X.IsSymm)) ∧
      (∀ b : Fin n → ℝ,
        (∀ μ : ℂ, IsComplexEig A μ → 1 < ‖μ‖) →
        ∃! P : Sq n, P.IsSymm ∧ lyapOp A P = Matrix.vecMulVec b b ∧
          P.PosSemidef ∧ (P.PosDef ↔ IsObservable A b)) ∧
      (InS n A 0 ↔
        ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧
          let M := Matrix.diagonal (fun i => Real.sqrt (p i)) * A *
            Matrix.diagonal (fun i => (Real.sqrt (p i))⁻¹)
          M.transpose * M = 1) ∧
      ((0 < n ∧ ∀ μ : ℂ, IsComplexEig A μ → 1 < ‖μ‖) → ¬ InS n A 0)) ∧
    ((∀ a β : ℝ,
        InS 1 (fun _ _ => a) (fun _ => β) ↔ (β = 0 ∧ |a| = 1) ∨ (β ≠ 0 ∧ 1 < |a|)) ∧
      (∀ a c d e b0 b1 : ℝ,
        InS 2 !![a, c; d, e] ![b0, b1] ↔
          ∃ p0 p1 : ℝ, 0 < p0 ∧ 0 < p1 ∧
            (a ^ 2 - 1) * p0 + d ^ 2 * p1 = b0 ^ 2 ∧
            a * c * p0 + d * e * p1 = b0 * b1 ∧
            c ^ 2 * p0 + (e ^ 2 - 1) * p1 = b1 ^ 2) ∧
      (∀ a c d e b0 b1 : ℝ,
        let Δ := (a ^ 2 - 1) * (e ^ 2 - 1) - c ^ 2 * d ^ 2
        Δ ≠ 0 →
        (InS 2 !![a, c; d, e] ![b0, b1] ↔
          0 < Δ * ((e ^ 2 - 1) * b0 ^ 2 - d ^ 2 * b1 ^ 2) ∧
          0 < Δ * ((a ^ 2 - 1) * b1 ^ 2 - c ^ 2 * b0 ^ 2) ∧
          a * c * ((e ^ 2 - 1) * b0 ^ 2 - d ^ 2 * b1 ^ 2) +
            d * e * ((a ^ 2 - 1) * b1 ^ 2 - c ^ 2 * b0 ^ 2) = Δ * b0 * b1))) := by sorry

end OMA.S_mo_349206_c2
