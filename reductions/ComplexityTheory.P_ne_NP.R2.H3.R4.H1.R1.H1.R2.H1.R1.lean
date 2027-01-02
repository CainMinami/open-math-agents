import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# Negated-Predicate & Complement-OWP Reduction (`R2.H3.R4.H1.R1.H1.R2.H1.R1`)

Reduces worst-case padded hard-core predicate hardness (`R2.H3.R4.H1.R1.H1.R2.H1`) to predicting
the complemented predicate `!(P x)` from the bit-complemented OWP image `(f (x.map (!·))).map (!·)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2_H1_R1

open ComplexityTheory

/-- Padded hard-core predicate hardness for the negated predicate `!P` on an injective equal-length OWP `f`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (P : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime P ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ pred : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime pred ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        pred ((List.replicate t false, List.replicate (2 ^ t) false), f x) = !(P x)

/-- Polynomial-time closure of negating a Boolean predicate and predictor output. -/
def H2 : Prop :=
  (∀ P : List Bool → Bool, IsPolyTime P → IsPolyTime (fun x : List Bool => !(P x))) ∧
  (∀ pred : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime pred →
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool => !(pred p)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2.H1 := by
  rintro ⟨f, P, hf, hP, hinj, hlen, hhard⟩ ⟨hNegP, hNegPred⟩
  refine ⟨f, fun x => !(P x), hf, hNegP P hP, hinj, hlen, ?_⟩
  rintro ⟨pred, hpred, hspec⟩
  exact hhard ⟨pred, hpred, hspec⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2_H1_R1
