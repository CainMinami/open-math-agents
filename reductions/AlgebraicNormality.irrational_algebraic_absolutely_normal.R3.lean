import FormalConjectures.Wikipedia.AlgebraicNormality

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R3

/-- Fractional-part reduction: proving Borel's absolute normality conjecture for irrational
algebraic numbers in `(0, 1)` implies it for all irrational algebraic reals. -/
def H1 : Prop :=
  (∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → AlgebraicNormality.IsIrrationalAlgebraic x →
      NormalNumber.IsAbsolutelyNormal x) →
    ∀ x : ℝ, AlgebraicNormality.IsIrrationalAlgebraic x → NormalNumber.IsAbsolutelyNormal x

/-- Borel's absolute normality conjecture restricted to the open unit interval `(0, 1)`. -/
def H2 : Prop :=
  ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → AlgebraicNormality.IsIrrationalAlgebraic x →
    NormalNumber.IsAbsolutelyNormal x

theorem main : H1 → H2 → type_of% @AlgebraicNormality.irrational_algebraic_absolutely_normal := by
  intro h1 h2
  exact h1 h2

end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R3
