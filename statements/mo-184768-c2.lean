-- corrects: mo-184768
import Mathlib

/-!
MathOverflow 184768, https://mathoverflow.net/questions/184768

We take the first motivational example in the revised question, the pointwise
Hölder exponent capped at one. We work at zero on the real line. A functional
on continuous representatives descends to germs precisely when it respects
eventual equality near zero. The witnesses below all have the same value at zero.
-/

namespace OMA.S_mo_184768_c2

open Filter Topology

/-- Exponents up to one admitting a local power bound at the base point. -/
def orders (f : C(ℝ, ℝ)) : Set ℝ :=
  {h | h ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x in 𝓝 (0 : ℝ), |f x - f 0| ≤ C * |x| ^ h}

/-- The capped pointwise Hölder exponent. -/
noncomputable def exponent (f : C(ℝ, ℝ)) : ℝ := sSup (orders f)

/-- This real-valued germ invariant cannot be obtained from point evaluation.
In fact, power cusps realize every positive value up to one. -/
theorem main :
    (∀ f g : C(ℝ, ℝ), ⇑f =ᶠ[𝓝 (0 : ℝ)] ⇑g → exponent f = exponent g) ∧
    (∀ f : C(ℝ, ℝ), exponent f ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a : ℝ, a ∈ Set.Ioc (0 : ℝ) 1 →
      ∃ f : C(ℝ, ℝ), (∀ x : ℝ, f x = |x| ^ a) ∧ f 0 = 0 ∧ exponent f = a) ∧
    ¬ ∃ F : ℝ → ℝ, ∀ f : C(ℝ, ℝ), exponent f = F (f 0) := by
  sorry

end OMA.S_mo_184768_c2
