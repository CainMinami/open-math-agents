-- corrects: mo-239017
import Mathlib

/-!
Trefoil Knot Seifert Minimal Surface Equation, https://mathoverflow.net/questions/239017
Credit: @pankajarm
Partial answer, negative: the question's ansatz cannot be repaired on the unit disc. Let f₁, f₂, f₃ be holomorphic on
the open unit disc, continuous up to the circle, with real parts on the circle equal to the question's trefoil
(cos θ - 2 cos 2θ, sin θ + 2 sin 2θ, 2 sin 3θ). `main` proves: such triples exist (the question's Γ₁, Γ₂, Γ₃);
each one equals the question's triple plus imaginary constants; so f₁'² + f₂'² + f₃'² = -16z - 36z⁴ on the disc,
which vanishes there only at z = 0 and at the cube roots of -4/9. So no choice of imaginary parts gives an isothermal
(Weierstrass) minimal disc with this parameterization of the boundary.
Other boundary parameterizations, and the genus-one minimal Seifert surface asked for, are not covered.
-/

namespace OMA.S_mo_239017_c2

open Complex Metric

/-- The trefoil of the question, as a map `ℝ → ℝ³`. -/
noncomputable def trefoil (θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ - 2 * Real.cos (2 * θ), Real.sin θ + 2 * Real.sin (2 * θ), 2 * Real.sin (3 * θ)]

/-- The holomorphic functions proposed in the question. -/
noncomputable def Gam (z : ℂ) : Fin 3 → ℂ :=
  ![z - 2 * z ^ 2, -I * (z + 2 * z ^ 2), -2 * I * z ^ 3]

/-- `f` is holomorphic on the open unit disc, continuous on the closed disc, and the real part of
`f (exp (iθ))` is the trefoil. -/
def Spans (f : ℂ → Fin 3 → ℂ) : Prop :=
  (∀ j, DiffContOnCl ℂ (fun z => f z j) (ball 0 1)) ∧
  ∀ (θ : ℝ) (j : Fin 3), (f (exp (θ * I)) j).re = trefoil θ j

theorem main :
    Spans Gam ∧
    ∀ f : ℂ → Fin 3 → ℂ, Spans f →
      (∃ c : Fin 3 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, ∀ j, f z j = Gam z j + c j * I) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ∑ j, (deriv (fun w => f w j) z) ^ 2 = -16 * z - 36 * z ^ 4) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ∑ j, (deriv (fun w => f w j) z) ^ 2 = 0 ↔ z = 0 ∨ z ^ 3 = -4 / 9) ∧
      ¬ ∀ z ∈ ball (0 : ℂ) 1, ∑ j, (deriv (fun w => f w j) z) ^ 2 = 0 := by sorry

end OMA.S_mo_239017_c2
