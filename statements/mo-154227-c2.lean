-- corrects: mo-154227
import Mathlib

/-!
Following Poloni's two-sided orthogonal action and Yang's follow-up on MO 154227,
we ask for sharp growth and decay bounds when the output frame is free, and
for the exact space of conserved linear observables. The operator norm is
the variational largest singular value. Both extremes must persist for all
forward times, even with the right singular directions fixed.
-/
namespace OMA.S_mo_154227_c2
open scoped RealInnerProductSpace
open Module
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Trajectory {n : ℕ} (M : E n →L[ℝ] E n) (x : ℝ → E n) : Prop :=
  ∀ t, HasDerivAt x (M (x t)) t

theorem main : ∀ (n : ℕ) [NeZero n] (M : E n →L[ℝ] E n),
    (∀ (P : E n ≃L[ℝ] E n) (B : E n →L[ℝ] E n),
      (∀ x, Trajectory M x → Trajectory B (P ∘ x)) ↔
      ∀ z, B z = P (M (P.symm z))) ∧
    (∀ w : E n, (∀ x, Trajectory M x → ∀ t, ⟪x t, w⟫ = ⟪x 0, w⟫) ↔
      w ∈ M.toLinearMap.rangeᗮ) ∧
    finrank ℝ M.toLinearMap.rangeᗮ + finrank ℝ M.toLinearMap.range = n ∧
    (∀ (U V : E n ≃ₗᵢ[ℝ] E n) (x : ℝ → E n),
      Trajectory (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (M.comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap)) x →
      ∀ t : ℝ, 0 ≤ t →
        ‖x 0‖ * Real.exp (-‖M‖ * t) ≤ ‖x t‖ ∧
        ‖x t‖ ≤ ‖x 0‖ * Real.exp (‖M‖ * t)) ∧
    ∃ v : E n, ‖v‖ = 1 ∧ ∀ a : ℝ, a = ‖M‖ ∨ a = -‖M‖ →
      ∃ (U : E n ≃ₗᵢ[ℝ] E n) (A : E n →L[ℝ] E n),
        (∀ z, A z = U (M z)) ∧
        A.toLinearMap.singularValues = M.toLinearMap.singularValues ∧
        finrank ℝ A.toLinearMap.range = finrank ℝ M.toLinearMap.range ∧
        Trajectory A (fun t => Real.exp (a * t) • v) := by sorry

end OMA.S_mo_154227_c2
