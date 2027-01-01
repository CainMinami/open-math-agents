-- corrects: mo-478017
import Mathlib

/-!
# Nonlinear random matrix equations
Paul Deerock, https://mathoverflow.net/questions/478017

Work over the reals with Δ = t D. Write y = Pᵀx, a = E[y] and
Bᵢ = E[yᵢ D]. Mixed moments are assumed integrable. By finite linearity
the two residuals in coordinates are
  eᵢ vⱼ - t ∑ₖ vₖ Bᵢₖⱼ   and   ∑ᵢ (Cᵢⱼ eᵢ - t ∑ₖ Bᵢⱼₖ Cᵢₖ),
where e = Cv - a. FirstOrder sets their constant and linear coefficients
to zero for C + t H and v + t w, allowing arbitrary first derivatives.
We classify all possible nonzero leading vectors. For every admissible
direction the displayed rank-at-most-one formula even cancels both
truncated residuals identically for all t.
-/
namespace OMA.S_mo_478017_c2

open MeasureTheory Matrix
variable {m n : ℕ}

def FirstOrder (a : Fin m → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : Prop :=
  ∃ (C H : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ),
    let e := fun i => (∑ k, C i k * v k) - a i
    let f := fun i => ∑ k, (H i k * v k + C i k * w k)
    (∀ i j, e i * v j = 0) ∧
    (∀ i j, f i * v j + e i * w j = ∑ k, v k * B i k j) ∧
    (∀ j, ∑ i, C i j * e i = 0) ∧
    (∀ j, ∑ i, (C i j * f i + H i j * e i - ∑ k, B i j k * C i k) = 0)

def Solves (a : Fin m → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) (C : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) : Prop :=
  let e := fun i => (∑ k, C i k * v k) - a i
  (∀ i j, e i * v j = t * ∑ k, v k * B i k j) ∧
  (∀ j, ∑ i, (C i j * e i - t * ∑ k, B i j k * C i k) = 0)

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m n r : ℕ)
    (P : Ω → Matrix (Fin r) (Fin m) ℝ) (D : Ω → Matrix (Fin n) (Fin n) ℝ)
    (x : Ω → Fin r → ℝ),
    let y := fun ω => (P ω).transpose.mulVec (x ω)
    (∀ i j, Measurable fun ω => P ω i j) →
    (∀ i, Measurable fun ω => x ω i) →
    (∀ i j, Measurable fun ω => D ω i j) →
    (∀ i, Integrable (fun ω => y ω i) μ) →
    (∀ j k, Integrable (fun ω => D ω j k) μ) →
    (∀ i j k, Integrable (fun ω => y ω i * D ω j k) μ) →
    (∀ j k, (∫ ω, D ω j k ∂μ) = 0) →
    (∀ᵐ ω ∂μ, (D ω).transpose = D ω) →
    let a := fun i => ∫ ω, y ω i ∂μ
    let B : Fin m → Matrix (Fin n) (Fin n) ℝ :=
      fun i j k => ∫ ω, y ω i * D ω j k ∂μ
    ∀ v : Fin n → ℝ, v ≠ 0 →
      (FirstOrder a B v ↔ ∃ evals : Fin m → ℝ,
        ∀ i j, (∑ k, B i j k * v k) = evals i * v j) ∧
      (∀ evals : Fin m → ℝ, (∀ i j, (∑ k, B i j k * v k) = evals i * v j) →
        ∀ t : ℝ, Solves a B t
          (fun i j => ((a i + t * evals i) / (∑ k, v k ^ 2)) * v j) v) := by
  sorry

end OMA.S_mo_478017_c2
