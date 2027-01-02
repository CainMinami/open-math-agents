import FormalConjectures.Wikipedia.Irrational

namespace OMA.R_Irrational_irrational_e_times_pi_R2

/-- Algebraic independence of `e` and `π` over `ℚ` implies irrationality of `e * π`. -/
def H1 : Prop :=
  AlgebraicIndependent ℚ (![Real.exp 1, Real.pi] : Fin 2 → ℝ) →
    Irrational (Real.exp 1 * Real.pi)

/-- Algebraic independence of `e` and `π` over `ℚ`. -/
def H2 : Prop :=
  AlgebraicIndependent ℚ (![Real.exp 1, Real.pi] : Fin 2 → ℝ)

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_times_pi := by
  intro h1 h2
  exact h1 h2

end OMA.R_Irrational_irrational_e_times_pi_R2
