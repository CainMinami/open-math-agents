-- corrects: mo-173531
import Mathlib

/-!
Algorithm to construct metric space endomorphism with controlled square,
https://mathoverflow.net/questions/173531
Credit: @pankajarm
Reduction of the search space. `main` proves, for a finite metric space `M` and `K ≥ 1`: (1) every map with
`K⁻¹ d(x,y) ≤ d(φ x, φ y)` is a bijection, so a solution `φ` exists iff a nonidentity `K`-biLipschitz
permutation `σ` with `d(σ² x, x) ≤ ε` exists; (2) if `0 ≤ ε` and `ε` is below every positive distance,
a solution exists iff a nonidentity `K`-biLipschitz involution exists. This is a partial answer: no
polynomial-time algorithm or hardness result is given.
-/

namespace OMA.S_mo_173531_c2

/-- `f` is `K`-biLipschitz. -/
def BiLip {M : Type} [MetricSpace M] (K : ℝ) (f : M → M) : Prop :=
  ∀ x y, K⁻¹ * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y

/-- `φ` is a solution of the problem: nonidentity, `K`-biLipschitz, `φ²` within `ε` of the identity. -/
def Sol {M : Type} [MetricSpace M] (K ε : ℝ) (φ : M → M) : Prop :=
  (∃ x, φ x ≠ x) ∧ BiLip K φ ∧ ∀ x, dist (φ (φ x)) x ≤ ε

theorem main :
    ∀ (M : Type) [Fintype M] [MetricSpace M] (K ε : ℝ), 1 ≤ K →
      (∀ φ : M → M, (∀ x y, K⁻¹ * dist x y ≤ dist (φ x) (φ y)) → Function.Bijective φ) ∧
      ((∃ φ : M → M, Sol K ε φ) ↔ ∃ σ : Equiv.Perm M, σ ≠ 1 ∧ Sol K ε σ) ∧
      (0 ≤ ε → (∀ x y : M, x ≠ y → ε < dist x y) →
        ((∃ φ : M → M, Sol K ε φ) ↔
          ∃ σ : Equiv.Perm M, σ ≠ 1 ∧ σ * σ = 1 ∧ BiLip K σ)) := by sorry

end OMA.S_mo_173531_c2
