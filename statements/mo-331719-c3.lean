-- corrects: mo-331719-c2
import Mathlib

/-!
Bounding injective holomorphic mappings on ℂ^n in the spirit of Andersén-Lempert.
Source: https://mathoverflow.net/questions/331719

This statement corrects `mo-331719-c2`, which only considered maps `F` that already belong
to `Aut_0^I(ℂ^n)` (holomorphic automorphisms) and placed `∃ φ` outside `∀ D ε`. The source
question asks whether, for every dimension `n ≥ 1` and every injective holomorphic map
`F : ℂ^n → ℂ^n` (not assumed surjective) with `F(0) = 0` and `dF(0) = I_n`, and every
`D > 0` and `ε > 0`, there exists `φ ∈ Aut_0^I(ℂ^n)` (depending on `D` and `ε`) such that
`sup_{‖x‖ = D} ‖F (φ x)‖ < D + ε`, where `ℂ^n` carries the standard Euclidean norm
`EuclideanSpace ℂ (Fin n)`.
-/

namespace OMA.S_mo_331719_c3

/-- `φ ∈ Aut_0^I(ℂ^n)`: a holomorphic automorphism of `ℂ^n` (with Euclidean norm)
fixing `0` with Fréchet derivative equal to the identity at `0`. -/
def IsAut0I {n : ℕ} (φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)) : Prop :=
  ∃ ψ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
    Differentiable ℂ φ ∧ Differentiable ℂ ψ ∧
    φ ∘ ψ = id ∧ ψ ∘ φ = id ∧
    φ 0 = 0 ∧ fderiv ℂ φ 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))

theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (F : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)),
      Differentiable ℂ F → Function.Injective F →
      F 0 = 0 → fderiv ℂ F 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) →
      ∀ D ε : ℝ, 0 < D → 0 < ε →
        ∃ φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n),
          IsAut0I φ ∧
          (⨆ x : {x : EuclideanSpace ℂ (Fin n) // ‖x‖ = D}, ‖F (φ x)‖) < D + ε := by
  sorry

end OMA.S_mo_331719_c3
