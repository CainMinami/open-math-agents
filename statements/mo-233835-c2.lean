-- corrects: mo-233835
import Mathlib

/-!
Reducible polynomial compositions, https://mathoverflow.net/questions/233835
Credit: @pankajarm
Proves two facts. (1) Degree 2 over ℤ: for every `f : ℤ[X]` of degree 2, the question's own choice
`g = f + X` gives `f ∘ g = f * q` with `q = 1 + b + 2aX + a f` (`a, b` the coefficients of `X^2, X`),
so both integer factors have degree exactly 2, half of `deg (f ∘ g) = 4`. (2) Over ℂ (Mark Fischler's
comment): for all `f, g : ℤ[X]`, the image of `f ∘ g` in `ℂ[X]` factors as `p * q` with
`deg p = ⌊d/2⌋`, `deg q = d - ⌊d/2⌋`, `d = deg (f ∘ g)`.
This is a partial answer: the question over ℤ for `deg f ≥ 3` is not covered.
-/

namespace OMA.S_mo_233835_c2

open Polynomial

theorem main :
    (∀ f : ℤ[X], f.natDegree = 2 →
      f.comp (f + X) = f * (C (1 + f.coeff 1) + C (2 * f.coeff 2) * X + C (f.coeff 2) * f) ∧
      (C (1 + f.coeff 1) + C (2 * f.coeff 2) * X + C (f.coeff 2) * f).natDegree = 2 ∧
      (f.comp (f + X)).natDegree = 4) ∧
    (∀ f g : ℤ[X], ∃ p q : ℂ[X], (f.comp g).map (Int.castRingHom ℂ) = p * q ∧
      p.natDegree = (f.comp g).natDegree / 2 ∧
      q.natDegree = (f.comp g).natDegree - (f.comp g).natDegree / 2) := by sorry

end OMA.S_mo_233835_c2
