-- corrects: mo-362278
import Mathlib

/-!
Estimates for tensors using local coordinates, https://mathoverflow.net/questions/362278
Credit: @pankajarm
Partial answer: question 1 at a single point, where `ω₀` is the identity matrix. The constant `C` is a bound
`Re R(u, ū, w, w̄) ≥ -C |u|² |w|²` for all vectors `u`, `w` (bisectional curvature), not a bound on components in a frame.
Proved: some `C ≥ 0` is such a bound; `C` is such a bound if and only if `Re ∑ R i j k l (A⁻¹) i j w k conj (w l)` is at
least `-C |w|² tr A⁻¹` for all positive definite `A` (the matrix of `ω_φ`) and all `w` (the components of `∂φ`); and if the
columns `e i` of a unitary matrix diagonalize `A` with eigenvalues `lam i`, these two quantities are
`∑ i, Re R(e i, conj (e i), w, conj w) / lam i` and `-C |w|² ∑ i, 1 / lam i`, as in the question.
No symmetry of `R` is assumed. Question 2, on how `C` depends on `ω₀` and its derivatives, is not treated.
-/

namespace OMA.S_mo_362278_c2

open Matrix ComplexOrder

/-- The real part of the contraction `∑ R i j k l * G i j * w k * conj (w l)`. -/
noncomputable def contract {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) (G : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℂ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * G i j * w k * star (w l)).re

/-- The real part of `R(u, ū, w, w̄)`. -/
noncomputable def bisec {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) (u w : Fin n → ℂ) : ℝ :=
  contract R (fun i j => u i * star (u j)) w

/-- The squared length of a vector. -/
noncomputable def len2 {n : ℕ} (w : Fin n → ℂ) : ℝ := ∑ i, ‖w i‖ ^ 2

/-- `-C` is a lower bound for the bisectional curvature of `R`. -/
def BisecBound {n : ℕ} (R : Fin n → Fin n → Fin n → Fin n → ℂ) (C : ℝ) : Prop :=
  ∀ u w, -C * len2 u * len2 w ≤ bisec R u w

theorem main : ∀ (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℂ),
    (∃ C, 0 ≤ C ∧ BisecBound R C) ∧
    (∀ C, BisecBound R C ↔ ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosDef → ∀ w,
      -C * len2 w * (A⁻¹).trace.re ≤ contract R A⁻¹ w) ∧
    (∀ U ∈ unitaryGroup (Fin n) ℂ, ∀ lam : Fin n → ℝ, (∀ i, 0 < lam i) →
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A = U * diagonal (fun i => (lam i : ℂ)) * star U →
      (A⁻¹).trace.re = ∑ i, 1 / lam i ∧
      ∀ w, contract R A⁻¹ w = ∑ i, bisec R (fun k => U k i) w / lam i) := by sorry

end OMA.S_mo_362278_c2
