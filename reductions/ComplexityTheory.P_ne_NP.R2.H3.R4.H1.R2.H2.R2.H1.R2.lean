import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R2.H2.R2.H1
-- Credit: @Zauberio

/-!
# 2-Step Iterated OWF Range Membership Reduction (`R2.H3.R4.H1.R2.H2.R2.H1.R2`)

Reduces padded range-membership hardness of a grounded equal-length OWF (`R2.H3.R4.H1.R2.H2.R2.H1`)
to padded range-membership hardness of its 2-step iterate `f'(w) := f (f w)` (`H1`): if `f` preserves
lengths and fixes `0^n`, then so does `f ∘ f`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2_H1_R2

open ComplexityTheory

/-- Existence of a grounded equal-length OWF `f` whose 2-step iterate `f ∘ f` has hard padded range membership. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧
    (∀ w, (f w).length = w.length) ∧
    (∀ n, f (List.replicate n false) = List.replicate n false) ∧
    ¬ ∃ test : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime test ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 3 * x.length ≤ t ^ 4 →
        (test ((List.replicate t false, List.replicate (2 ^ t) false), x) = true ↔
          ∃ w : List Bool, w.length = x.length ∧ f (f w) = x)

/-- Polynomial-time closure of self-composing a polynomial-time function `f ↦ f ∘ f`. -/
def H2 : Prop :=
  ∀ f : List Bool → List Bool, IsPolyTime f → IsPolyTime (fun w : List Bool => f (f w))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2.H1 := by
  rintro ⟨f, hf, hflen, hf0, hfhard⟩ hComp
  exact ⟨fun w => f (f w), hComp f hf, fun w => by dsimp only; rw [hflen, hflen],
    fun n => by dsimp only; rw [hf0, hf0], hfhard⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R2_H2_R2_H1_R2
