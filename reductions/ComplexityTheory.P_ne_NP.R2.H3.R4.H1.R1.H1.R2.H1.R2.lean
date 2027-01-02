import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R2.H1
-- Credit: @Zauberio

/-!
# XOR-Combined Two-Predicate Hard-Core Reduction (`R2.H3.R4.H1.R1.H1.R2.H1.R2`)

Reduces worst-case padded hard-core predicate hardness (`R2.H3.R4.H1.R1.H1.R2.H1`) to a pair of
polynomial-time predicates `(P₁, P₂)` whose parity `xor (P₁ x) (P₂ x)` is hard to compute from
`(pad, f x)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2_H1_R2

open ComplexityTheory

/-- Padded hard-core parity hardness: no polytime predictor computes `xor (P₁ x) (P₂ x)` from `(pad, f x)`. -/
def H1 : Prop :=
  ∃ (f : List Bool → List Bool) (P₁ P₂ : List Bool → Bool),
    IsPolyTime f ∧ IsPolyTime P₁ ∧ IsPolyTime P₂ ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ pred : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime pred ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        pred ((List.replicate t false, List.replicate (2 ^ t) false), f x) = xor (P₁ x) (P₂ x)

/-- Polynomial-time closure of XOR-combining two Boolean predicates. -/
def H2 : Prop :=
  ∀ P₁ P₂ : List Bool → Bool, IsPolyTime P₁ → IsPolyTime P₂ →
    IsPolyTime (fun x : List Bool => xor (P₁ x) (P₂ x))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2.H1 := by
  rintro ⟨f, P₁, P₂, hf, hP₁, hP₂, hinj, hlen, hhard⟩ hXor
  exact ⟨f, fun x => xor (P₁ x) (P₂ x), hf, hXor P₁ P₂ hP₁ hP₂, hinj, hlen, hhard⟩

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R2_H1_R2
