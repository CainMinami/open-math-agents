-- corrects: mo-451397
import Mathlib

/-!
When is the reciprocal of an eigenfunction of the Laplacian on a domain Ω integrable?
https://mathoverflow.net/questions/451397
Credit: @pankajarm
Partial answer, for the separated eigenfunctions of the cube `(0,π)^n` in every dimension `n ≥ 1`. Take
`u x = ∏ sin (k i * x i)` with all `k i ≥ 1` (Dirichlet), or `u x = ∏ cos (k i * x i)` with `k ≠ 0` (Neumann). Proved:
`-Δu = (∑ k i ^ 2) u`, the boundary condition holds, and for `α > 0` the function `|u|^(-α)` is integrable on the cube if
and only if `α < 1`. So the threshold `1` does not depend on the eigenvalue or on `n` within these families. Other
eigenfunctions of the cube (sums of separated ones with equal eigenvalue) and other domains are not covered.
-/

namespace OMA.S_mo_451397_c2
open MeasureTheory

/-- The open cube `(0,π)^n`. -/
def cube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Ioo 0 Real.pi

/-- The closed cube `[0,π]^n`. -/
def closedCube (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc 0 Real.pi

/-- The separated function `x ↦ ∏ φ (k i * x i)`. -/
def separated {n : ℕ} (φ : ℝ → ℝ) (k : Fin n → ℕ) (x : Fin n → ℝ) : ℝ := ∏ i, φ (k i * x i)

/-- The partial derivative in direction `i`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t => u (Function.update x i t)) (x i)

/-- The Laplacian, as the sum of the second partial derivatives. -/
noncomputable def laplacian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, partialDeriv i (partialDeriv i u) x

theorem main : ∀ (n : ℕ) (k : Fin n → ℕ), 1 ≤ n →
    ((∀ i, 1 ≤ k i) →
      (∀ x, -laplacian (separated Real.sin k) x = (∑ i, (k i : ℝ) ^ 2) * separated Real.sin k x) ∧
      (∀ x ∈ closedCube n \ cube n, separated Real.sin k x = 0) ∧
      ∀ α : ℝ, 0 < α → (IntegrableOn (fun x => |separated Real.sin k x| ^ (-α)) (cube n) ↔ α < 1)) ∧
    (k ≠ 0 →
      (∀ x, -laplacian (separated Real.cos k) x = (∑ i, (k i : ℝ) ^ 2) * separated Real.cos k x) ∧
      (∀ x ∈ closedCube n, ∀ i, x i = 0 ∨ x i = Real.pi → partialDeriv i (separated Real.cos k) x = 0) ∧
      ∀ α : ℝ, 0 < α → (IntegrableOn (fun x => |separated Real.cos k x| ^ (-α)) (cube n) ↔ α < 1)) := by sorry

end OMA.S_mo_451397_c2
