import OMAStatements.S_mo_506403

-- Reduction mo-506403.R1 of How much can we salvage from Friedman result for uncountable models of arithmetic?
-- Credit: @adavidzh

namespace OMA.R_mo_506403_R1
open OMA.S_mo_506403
open FirstOrder

/-- First half. -/
def H1 : Prop :=
  ∀ (M : Type) [arith.Structure M], Nonempty M → IsPA M →
    (∃ x : M, ∀ n : ℕ, x ≠ succ^[n] zero) →
      ∃ I : arith.Substructure M, IsProperInitialSegment I ∧ Nonempty (I ↪ₑ[arith] M)

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : Type) [arith.Structure M], ¬ Nonempty M → IsPA M →
    (∃ x : M, ∀ n : ℕ, x ≠ succ^[n] zero) →
      ∃ I : arith.Substructure M, IsProperInitialSegment I ∧ Nonempty (I ↪ₑ[arith] M)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_506403.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M _inst1
  by_cases hc : Nonempty M
  · exact @h1 M _inst1 hc
  · exact @h2 M _inst1 hc

end OMA.R_mo_506403_R1
