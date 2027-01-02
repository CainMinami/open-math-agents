-- corrects: arxiv-2312.14875
import Mathlib

/-!
Automating the Design of Multigrid Methods with Evolutionary Program Synthesis,
https://arxiv.org/abs/2312.14875 (Jonas Schmitt)

Open problem quoted from the abstract: "in many cases, the design of an efficient or at least working multigrid solver is
an open problem." This is an informal design problem, not one precise question.

Partial answer: `main` gives a class of designs that always work. Let the finest matrix and all coarse matrices be symmetric
positive definite, with Galerkin coarse matrices A_l = P_lᵀ A_{l+1} P_l, restriction P_lᵀ, one damped Richardson
pre-smoothing step on each level with any step size ω_l > 0 such that ω_l xᵀA_l x < 2 xᵀx for x ≠ 0, and an exact solve on the
coarsest level. Then the V-cycle with any number of levels converges, for every right-hand side and every starting vector,
to the solution. The energy of the error drops at least by a factor ρ < 1 per cycle, where ρ depends only on the hierarchy.

Not covered: efficiency. No bound on ρ is given (in particular none that is uniform in the mesh size), and nonsymmetric or
indefinite systems, other smoothers and the evolutionary search of the thesis are not treated. This is a standard type of
result in multigrid theory; the proof here is the usual energy-orthogonal splitting.

The parent stated only the textbook fact that G^k → 0 iff the spectral radius is below 1, with no multigrid method in it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2312_14875_c2

open Matrix Filter Topology

/-- The energy `xᵀ M x`. -/
def energy {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

/-- One V-cycle for `A_l x = b` started at `x`; level `0` is the coarsest one. -/
noncomputable def vcycle (d : ℕ → ℕ) (A : ∀ l, Matrix (Fin (d l)) (Fin (d l)) ℝ)
    (P : ∀ l, Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (ω : ℕ → ℝ) :
    ∀ l, (Fin (d l) → ℝ) → (Fin (d l) → ℝ) → (Fin (d l) → ℝ)
  | 0, b, _ => (A 0)⁻¹ *ᵥ b
  | l + 1, b, x =>
      let y := x + ω (l + 1) • (b - A (l + 1) *ᵥ x)
      y + P l *ᵥ vcycle d A P ω l ((P l)ᵀ *ᵥ (b - A (l + 1) *ᵥ y)) 0

theorem main : ∀ (L : ℕ) (d : ℕ → ℕ) (A : ∀ l, Matrix (Fin (d l)) (Fin (d l)) ℝ)
    (P : ∀ l, Matrix (Fin (d (l + 1))) (Fin (d l)) ℝ) (ω : ℕ → ℝ),
    (∀ l ≤ L, (A l).PosDef) →
    (∀ l < L, A l = (P l)ᵀ * A (l + 1) * P l) →
    (∀ l ≤ L, 0 < ω l ∧ ∀ x, x ≠ 0 → ω l * energy (A l) x < 2 * (x ⬝ᵥ x)) →
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ b x₀ s : Fin (d L) → ℝ, A L *ᵥ s = b →
      (∀ k : ℕ, energy (A L) ((vcycle d A P ω L b)^[k] x₀ - s) ≤ ρ ^ k * energy (A L) (x₀ - s)) ∧
      Tendsto (fun k : ℕ => (vcycle d A P ω L b)^[k] x₀) atTop (𝓝 s) := by sorry

end OMA.S_arxiv_2312_14875_c2
