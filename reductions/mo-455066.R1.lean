import OMAStatements.S_mo_455066

-- Reduction mo-455066.R1 of Are bounded groups of thin operators on Hilbert space similar to groups of unitaries?
-- Credit: @adavidzh

namespace OMA.R_mo_455066_R1
open OMA.S_mo_455066

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Subgroup InvertibleOperator), Nonempty (Subgroup InvertibleOperator) → (∃ C : ℝ, ∀ T : G, ‖(T.val : Operator)‖ ≤ C) →
      (∀ T : G, IsCompactOperator
        (((T.val : Operator) - ContinuousLinearMap.id ℂ H) : H → H)) →
      ∃ S : InvertibleOperator, ∀ (T : G) (x : H),
        ‖S (T.val (S.symm x))‖ = ‖x‖

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Subgroup InvertibleOperator), ¬ Nonempty (Subgroup InvertibleOperator) → (∃ C : ℝ, ∀ T : G, ‖(T.val : Operator)‖ ≤ C) →
      (∀ T : G, IsCompactOperator
        (((T.val : Operator) - ContinuousLinearMap.id ℂ H) : H → H)) →
      ∃ S : InvertibleOperator, ∀ (T : G) (x : H),
        ‖S (T.val (S.symm x))‖ = ‖x‖

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_455066.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G
  by_cases hc : Nonempty (Subgroup InvertibleOperator)
  · exact @h1 G hc
  · exact @h2 G hc

end OMA.R_mo_455066_R1
