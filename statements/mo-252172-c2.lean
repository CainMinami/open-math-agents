-- corrects: mo-252172
import Mathlib

/-!
MathOverflow 252172. Work after Bloch reduction, as in the question.
V is the space of periodic cell states. Only values of H k on D k matter.
The discrete band hypothesis is expressed by normalized eigenvectors whose
inner products separate states (completeness), with energies escaping to infinity.
Momentum is in the extended zone representation. Strict inequalities describe
zero-temperature filling away from the chemical potential.
-/
namespace OMA.S_mo_252172_c2
open Filter
open scoped InnerProductSpace
abbrev Momentum := EuclideanSpace ℝ (Fin 3)

def PartialBand (e : Momentum → ℝ) (μ : ℝ) : Prop :=
  (∃ p, e p < μ) ∧ (∃ q, μ < e q)

def Interface (e : Momentum → ℝ) (μ : ℝ) : Set Momentum :=
  closure {p | e p < μ} ∩ closure {p | μ < e p}

theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (D : Momentum → Submodule ℂ V) (H : Momentum → V → V)
      (u : ℕ → Momentum → V) (E : ℕ → Momentum → ℝ) (μ : ℝ),
    (∀ k, ∀ x ∈ D k, ∀ y ∈ D k, ⟪H k x, y⟫_ℂ = ⟪x, H k y⟫_ℂ) →
    (∀ n k, u n k ∈ D k ∧ ‖u n k‖ = 1 ∧ H k (u n k) = (E n k : ℂ) • u n k) →
    (∀ k x, (∀ n, ⟪u n k, x⟫_ℂ = 0) → x = 0) →
    (∀ n, Continuous (E n)) →
    (∀ k, Tendsto (fun n => E n k) atTop atTop) →
    {k | ∃ x ∈ D k, x ≠ 0 ∧ H k x = (μ : ℂ) • x} =
      ⋃ n, {k | E n k = μ} ∧
    (∀ n, PartialBand (E n) μ →
      (∃ k, E n k = μ) ∧
      ¬ ∃ R : ℝ, ∀ k m, E m k ≠ μ → (E m k < μ ↔ ‖k‖ < R)) ∧
    (∀ n, Interface (E n) μ ⊆ {k | E n k = μ}) ∧
    ((∀ n k, E n k = μ → k ∈ Interface (E n) μ) →
      {k | ∃ x ∈ D k, x ≠ 0 ∧ H k x = (μ : ℂ) • x} =
        ⋃ n : {n // PartialBand (E n) μ}, Interface (E n.val) μ) := by sorry
end OMA.S_mo_252172_c2
