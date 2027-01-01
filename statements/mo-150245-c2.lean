-- corrects: mo-150245
import Mathlib

/-!
Fausto Gozzi's question on homogeneous zero-Hopf dynamics
https://mathoverflow.net/questions/150245

We formalize the simplification by scaling and the limits of what the crossing
can predict. Even with identical linearizations along the parameter family at
the same nonzero equilibrium, arbitrarily small periodic orbits at the crossing
can coexist in one model while the other has none at any parameter.
-/

namespace OMA.S_mo_150245_c2

open Polynomial
abbrev Phase := Fin 3 → ℝ

def Homogeneous (F : Phase → Phase) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x, F (r • x) = r • F x

def IntegralCurve (F : Phase → Phase) (γ : ℝ → Phase) : Prop :=
  ∀ t, HasDerivAt γ (F (γ t)) t

def Cycle (F : Phase → Phase) (γ : ℝ → Phase) : Prop :=
  IntegralCurve F γ ∧ (∃ T : ℝ, 0 < T ∧ Function.Periodic γ T) ∧ ∃ s t, γ s ≠ γ t

def FamilyAt (F : ℝ → Phase → Phase) (v e : Phase) (A : ℝ → Phase →L[ℝ] Phase) : Prop :=
  ∀ d, Homogeneous (F d) ∧ (∀ x, F d x = 0 ↔ ∃ r : ℝ, x = r • v) ∧
    HasFDerivAt (F d) (A d) e

theorem main :
    (∀ (F : Phase → Phase), Homogeneous F →
      ∀ (γ : ℝ → Phase), IntegralCurve F γ → ∀ (l : Phase →L[ℝ] ℝ) (t : ℝ),
        0 < l (γ t) →
        let u := fun s : ℝ ↦ (l (γ s))⁻¹ • γ s
        l (u t) = 1 ∧ HasDerivAt u (F (u t) - l (F (u t)) • u t) t ∧
        HasDerivAt (fun s ↦ l (γ s)) (l (γ t) * l (F (u t))) t) ∧
    ∃ (F G : ℝ → Phase → Phase) (v e : Phase) (A : ℝ → Phase →L[ℝ] Phase)
      (μ ν : ℝ → ℝ) (d₀ : ℝ),
      v ≠ 0 ∧ e ≠ 0 ∧ (∃ r : ℝ, e = r • v) ∧
      FamilyAt F v e A ∧ FamilyAt G v e A ∧
      (∀ d, (A d).toLinearMap.charpoly = X * ((X - C (μ d))^2 + C ((ν d)^2))) ∧
      μ d₀ = 0 ∧ ν d₀ ≠ 0 ∧ DifferentiableAt ℝ μ d₀ ∧ deriv μ d₀ ≠ 0 ∧
      (∀ ε : ℝ, 0 < ε → ∃ γ, Cycle (F d₀) γ ∧ ∀ t, ‖γ t - e‖ < ε) ∧
      (∀ d γ, ¬ Cycle (G d) γ) := by sorry

end OMA.S_mo_150245_c2
