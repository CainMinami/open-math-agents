-- corrects: mo-32426
import Mathlib

/-!
An example for https://mathoverflow.net/questions/32426.
Take the real vector space of all locally constant real functions on the
product of continuum many discrete two-point spaces. Its definition uses
only the product topology. The basis consists of indicators of positive
cylinders, including the constant one for the empty set of coordinates.
-/
namespace OMA.S_mo_32426_c2

noncomputable def cylinder (s : Finset ℝ) (x : ℝ → Bool) : ℝ :=
  if ∀ i ∈ s, x i = true then 1 else 0

theorem main :
    Uncountable (Finset ℝ) ∧
    LinearIndependent ℝ cylinder ∧
    ∀ f : (ℝ → Bool) → ℝ,
      f ∈ Submodule.span ℝ (Set.range cylinder) ↔ IsLocallyConstant f := by sorry

end OMA.S_mo_32426_c2
