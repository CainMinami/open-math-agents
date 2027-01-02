-- corrects: mo-424839
import Mathlib

/-!
# Existence of invariant valuations
https://mathoverflow.net/questions/424839

For each automorphism, existence is characterized by a test involving only
ring operations and integrality. The ratios include their own inverses
by replacing x with its inverse.
-/

namespace OMA.S_mo_424839_c2

def ratios {K : Type} [Field K] (σ : K ≃+* K) : Set K :=
  {y | ∃ x : K, x ≠ 0 ∧ y = σ x / x}

theorem main :
    ∀ (K : Type) [Field K] (σ : K ≃+* K),
      (∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (v : Valuation K Γ),
        (∃ x ≠ 0, v x ≠ 1) ∧ ∀ x, v (σ x) = v x) ↔
      (integralClosure (Subring.closure (ratios σ)) K).toSubring ≠ ⊤ := by
  sorry

end OMA.S_mo_424839_c2
