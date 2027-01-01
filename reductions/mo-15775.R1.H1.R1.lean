import OMAReductions.R_mo_15775_R1

-- Reduction mo-15775.R1.H1.R1 of step mo-15775.R1.H1
-- Credit: @adavidzh

universe u


namespace OMA.R_mo_15775_R1_H1_R1

open OMA.S_mo_15775
open scoped BigOperators ENNReal NNReal
open OMA.R_mo_15775_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (a b : B), Nonempty B → (∀ r s : ℝ, r ^ 2 + s ^ 2 = 1 →
      ∀ v : B, star v * v = 1 → v * star v = 1 →
      ‖(r • a + s • b) + star v * (r • b - s • a)‖ ^ 2 ≤ 2) →
    ‖star a * a + star b * b‖ ≤ 1

-- A single unitary has a uniform row deficit on a positive right ideal.
-- Seek a contractive bimodule map increasing a column norm, after
-- excluding all finite paired columns with compact coefficient ranges.
-- For every mixed word on bounded inputs, finitely many polynomials
-- must approximate its output to a given tolerance. The choice among
-- these polynomials may depend on the inputs.

/-- Second half. -/
def H2 : Prop :=
  ∀ (B : Type) [CStarAlgebra B] (a b : B), ¬ Nonempty B → (∀ r s : ℝ, r ^ 2 + s ^ 2 = 1 →
      ∀ v : B, star v * v = 1 → v * star v = 1 →
      ‖(r • a + s • b) + star v * (r • b - s • a)‖ ^ 2 ≤ 2) →
    ‖star a * a + star b * b‖ ≤ 1

-- A single unitary has a uniform row deficit on a positive right ideal.
-- Seek a contractive bimodule map increasing a column norm, after
-- excluding all finite paired columns with compact coefficient ranges.
-- For every mixed word on bounded inputs, finitely many polynomials
-- must approximate its output to a given tolerance. The choice among
-- these polynomials may depend on the inputs.

theorem main : H1 → H2 →
    OMA.R_mo_15775_R1.H1 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro B _inst1 a b
  by_cases hc : Nonempty B
  · exact @h1 B _inst1 a b hc
  · exact @h2 B _inst1 a b hc

end OMA.R_mo_15775_R1_H1_R1
