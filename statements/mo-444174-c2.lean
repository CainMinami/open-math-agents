-- corrects: mo-444174
import Mathlib

/-! # Is there a co-Stokes theorem? (with the codifferential)

Source: https://mathoverflow.net/questions/444174

Credit: corrected statement: @TataSatyaPratheek.

We test the proposed universal identity on positively oriented Euclidean
intervals. In the unit coframe `dx`, a one-form is represented by its smooth
coefficient `f`. Its formal-adjoint codifferential is `-f'`, its Hodge star
is `f`, and the induced boundary orientation counts the right endpoint
positively and the left endpoint negatively.

What was corrected (review issue #295220, following #236336): the previous edition `mo-444174`
put `f b - f a` on the right-hand side, so that, since the integrand is the codifferential `-f'`,
it contradicted the fundamental theorem of calculus by a sign. Here the right-hand side is
`f a - f b`, the value the one-dimensional identity actually has with this codifferential;
the integrand and the hypotheses are unchanged.
-/
namespace OMA.S_mo_444174_c2

open scoped ContDiff

theorem main : ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
    (∫ x in a..b, -deriv f x) = f a - f b := by sorry

end OMA.S_mo_444174_c2
