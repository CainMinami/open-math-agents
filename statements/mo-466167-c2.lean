-- corrects: mo-466167
import Mathlib

/-!
Norm estimate for parabolic SPDE solution, https://mathoverflow.net/questions/466167
Credit: @pankajarm
This is a partial answer, for the numerical scheme and not for the SPDE itself. The equation is discretised on a grid ι
with a linear discrete gradient D, drift b(t,x) = -D*(g₁(t,Dx) Dx), noise multiplied pointwise by g₂(t,Dx), and
the Euler-Maruyama step X_(k+1) = X_k + h b(t_k,X_k) + g₂(t_k,DX_k) Σ_j √(h q_j) ξ_(k,j) e_j, where ξ_k is centred with
unit covariance and independent of the past. Assume g₁, g₂ measurable, 0 ≤ ν ≤ g₁ ≤ M, g₂² ≤ A + B|z|² and E‖X_0‖² < ∞.
`main`: (1) E‖X_(k+1)‖² = E‖X_k + h b‖² + h Σ_j q_j E‖g₂ e_j‖², the exact
discrete Itô formula; (2) if moreover Σ_j q_j e_j² ≤ K, ‖Dy‖² ≤ L‖y‖² and K B + h M² L ≤ 2ν, then
E‖X_k‖² ≤ E‖X_0‖² + k h K A |ι|. Norms are Euclidean (times the cell volume for L²); convergence as the grid is refined
is not covered. The earlier statement assumed the energy identity instead of deriving it.
-/

namespace OMA.S_mo_466167_c2

open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d J : ℕ}

/-- Discrete `∇ · (g₁(t,∇x) ∇x)`: minus the adjoint of the discrete gradient applied to the flux. -/
noncomputable def drift (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d)))
    (g₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun l => -∑ i, inner ℝ (g₁ t (D x i) • D x i) (D (EuclideanSpace.single l 1) i)

/-- `σ(t,x) y = g₂(t,∇x) y`, a pointwise product on the grid. -/
noncomputable def sig (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d)))
    (g₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => g₂ t (D x i) * y i

theorem main : ∀ {Ω : Type} [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type} [Fintype ι] [DecidableEq ι] {d J : ℕ}
    (D : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → EuclideanSpace ℝ (Fin d)))
    (g₁ g₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (q : Fin J → ℝ) (e : Fin J → EuclideanSpace ℝ ι)
    (h ν M A B K L : ℝ) (ℱ : Filtration ℕ m0)
    (ξ : ℕ → Ω → Fin J → ℝ) (X : ℕ → Ω → EuclideanSpace ℝ ι),
    0 < h → 0 ≤ ν → 0 ≤ A → 0 ≤ B → (∀ j, 0 ≤ q j) →
    (∀ t, Measurable (g₁ t) ∧ Measurable (g₂ t)) →
    (∀ t z, ν ≤ g₁ t z ∧ g₁ t z ≤ M ∧ g₂ t z ^ 2 ≤ A + B * ‖z‖ ^ 2) →
    Measurable[ℱ 0] (X 0) → Integrable (fun ω => ‖X 0 ω‖ ^ 2) P →
    (∀ k, Measurable[ℱ (k + 1)] (ξ k) ∧ Indep (ℱ k) (MeasurableSpace.comap (ξ k) inferInstance) P) →
    (∀ k j, MemLp (fun ω => ξ k ω j) 2 P ∧ ∫ ω, ξ k ω j ∂P = 0) →
    (∀ k i j, ∫ ω, ξ k ω i * ξ k ω j ∂P = if i = j then 1 else 0) →
    (∀ k ω, X (k + 1) ω = X k ω + h • drift D g₁ (k * h) (X k ω) +
      sig D g₂ (k * h) (X k ω) (∑ j, (√(h * q j) * ξ k ω j) • e j)) →
    (∀ k, Integrable (fun ω => ‖X k ω‖ ^ 2) P ∧
      ∫ ω, ‖X (k + 1) ω‖ ^ 2 ∂P = (∫ ω, ‖X k ω + h • drift D g₁ (k * h) (X k ω)‖ ^ 2 ∂P) +
        h * ∑ j, q j * ∫ ω, ‖sig D g₂ (k * h) (X k ω) (e j)‖ ^ 2 ∂P) ∧
    ((∀ i, ∑ j, q j * e j i ^ 2 ≤ K) → (∀ y, ∑ i, ‖D y i‖ ^ 2 ≤ L * ‖y‖ ^ 2) →
      K * B + h * M ^ 2 * L ≤ 2 * ν →
      ∀ k : ℕ, ∫ ω, ‖X k ω‖ ^ 2 ∂P ≤ (∫ ω, ‖X 0 ω‖ ^ 2 ∂P) + k * h * K * A * Fintype.card ι) := by sorry

end OMA.S_mo_466167_c2
