-- corrects: mo-344209
import Mathlib

/-!
Can one always modify normal crossing divisors to strict normal crossing by finite cover?
https://mathoverflow.net/questions/344209
Credit: @pankajarm

This treats the test case of the question: the nodal cubic `B : y² = x³ + x²` in the complex plane and double covers
`Y : w² = g(x, y)` with `g` a polynomial. `B` is the image of `t ↦ (t² - 1, t³ - t)`, and the preimage of `B` is taken to
split into two rational curves, which means `g(t² - 1, t³ - t) = h(t)²` for a polynomial `h`. Proved: the preimage is
then the union of the curves `w = h(t)` and `w = -h(t)`; the first has no self-crossing exactly when `h(1) ≠ h(-1)`;
and in that case the two curves meet in exactly `2 + #{roots of h} ≥ 3` points. So two smooth rational curves
meeting in only two points never occur, and the obstruction is a root of `h`. Three points do occur, for `w² = x + 1`.
This is a partial answer: the general question on `(X, B)` stays open here, and the fact that every double cover
of the plane has the form `w² = g` is not proved.
-/

namespace OMA.S_mo_344209_c2

open Polynomial

/-- The part over the nodal cubic `y² = x³ + x²` of the double cover `w² = g(x, y)`; points are `(x, y, w)`. -/
def preimage (g : MvPolynomial (Fin 2) ℂ) : Set (ℂ × ℂ × ℂ) :=
  {p | p.2.1 ^ 2 = p.1 ^ 3 + p.1 ^ 2 ∧ p.2.2 ^ 2 = MvPolynomial.eval ![p.1, p.2.1] g}

/-- The lift `t ↦ (t² - 1, t³ - t, h(t))` of the parametrization of the nodal cubic. -/
noncomputable def lift (h : ℂ[X]) (t : ℂ) : ℂ × ℂ × ℂ := (t ^ 2 - 1, t ^ 3 - t, h.eval t)

/-- The double cover `w² = g` splits over the cubic, with square root `h`. -/
def SplitsBy (g : MvPolynomial (Fin 2) ℂ) (h : ℂ[X]) : Prop :=
  MvPolynomial.aeval ![(X ^ 2 - 1 : ℂ[X]), X ^ 3 - X] g = h ^ 2

theorem main :
    (∀ (g : MvPolynomial (Fin 2) ℂ) (h : ℂ[X]), SplitsBy g h →
      preimage g = Set.range (lift h) ∪ Set.range (lift (-h)) ∧
      (Function.Injective (lift h) ↔ h.eval 1 ≠ h.eval (-1)) ∧
      (Function.Injective (lift h) →
        (Set.range (lift h) ∩ Set.range (lift (-h))).ncard = 2 + h.roots.toFinset.card ∧
        3 ≤ (Set.range (lift h) ∩ Set.range (lift (-h))).ncard)) ∧
    (∃ (g : MvPolynomial (Fin 2) ℂ) (h : ℂ[X]), g = MvPolynomial.X 0 + 1 ∧ SplitsBy g h ∧
      Function.Injective (lift h) ∧ (Set.range (lift h) ∩ Set.range (lift (-h))).ncard = 3) := by sorry

end OMA.S_mo_344209_c2
