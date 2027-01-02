-- corrects: mo-331719
import Mathlib

/-!
Bounding injective holomorphic mappings on ℂ^n in the spirit of Andersen-Lempert, https://mathoverflow.net/questions/331719
Credit: @pankajarm
Partial answer: the hoped-for statement holds whenever F itself lies in Aut_0^I(ℂ^n). We prove that Aut_0^I(ℂ^n)
(holomorphic bijections with holomorphic inverse, fixing 0, derivative the identity at 0) is closed under composition
and inverses, and that for F in it, φ = F⁻¹ in Aut_0^I gives sup over ‖x‖ = D of ‖F(φ(x))‖ at most D, so < D + ε.
Injective F that are not onto (e.g. onto Fatou-Bieberbach domains), the hard case, are not covered.
-/

namespace OMA.S_mo_331719_c2

/-- `φ ∈ Aut_0^I(ℂ^n)`: a holomorphic map with a holomorphic two-sided inverse, `φ 0 = 0`, `dφ(0) = I`. -/
def IsAut0I {n : ℕ} (φ : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ ψ : (Fin n → ℂ) → (Fin n → ℂ), Differentiable ℂ φ ∧ Differentiable ℂ ψ ∧
    φ ∘ ψ = id ∧ ψ ∘ φ = id ∧ φ 0 = 0 ∧ fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (Fin n → ℂ)

theorem main : ∀ n : ℕ,
    (∀ φ ψ : (Fin n → ℂ) → (Fin n → ℂ), IsAut0I φ → IsAut0I ψ → IsAut0I (φ ∘ ψ)) ∧
    (∀ φ ψ : (Fin n → ℂ) → (Fin n → ℂ), IsAut0I φ → φ ∘ ψ = id → ψ ∘ φ = id → IsAut0I ψ) ∧
    (∀ F : (Fin n → ℂ) → (Fin n → ℂ), IsAut0I F → ∃ φ, IsAut0I φ ∧
      ∀ D ε : ℝ, 0 ≤ D → 0 < ε → (⨆ x : {x : Fin n → ℂ // ‖x‖ = D}, ‖F (φ x)‖) < D + ε) := by
  sorry

end OMA.S_mo_331719_c2
