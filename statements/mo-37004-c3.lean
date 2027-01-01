-- corrects: mo-37004-c2
import Mathlib

namespace OMA.S_mo_37004_c3

abbrev A : Type :=
  MvPolynomial (Fin 2) ℂ ⧸
    Ideal.span {(MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - 1) :
      MvPolynomial (Fin 2) ℂ)}

noncomputable def x : A := Ideal.Quotient.mk _ (MvPolynomial.X 0)
noncomputable def y : A := Ideal.Quotient.mk _ (MvPolynomial.X 1)

open Polynomial

/-!
MathOverflow 37004, https://mathoverflow.net/questions/37004

This edition corrects `mo-37004-c2` by answering both parts of the question:
1. The natural morphism from the **full** strict transform of `y³ = x²(x - 1)` in
   the blow-up at the origin to the curve `Spec A` is a **finite** morphism.
2. In the single affine `s`-chart `S = A[s] / (x - y s, y - (x - 1) s²)`
   (which is canonically isomorphic to `ℂ[x, y, s] / (x - y s, y - s²(x - 1))`,
   since `y³ - x²(x - 1) = y²(y - s²(x - 1)) - (x - 1)(x + y s)(x - y s)` already
   lies in `(x - y s, y - s²(x - 1))`), the element `s` is **not** integral over `A`
   (so that single chart is neither integral nor finite over `A`).

The previous edition `mo-37004-c2` established the affine-cover finiteness of the
full strict transform, whose formulation (`A`, `x`, `y`, `sIdeal`, `tIdeal`,
`finiteOn`) is reused here, but omitted both the non-integrality of `s` over `A`
and the explicit gluing isomorphism between the two strict-transform charts.

Blowing up the origin gives two strict-transform charts:
- Substituting `x = y s` and saturating by `y` (cancelling `y²`) gives
  `S = A[s] / (x - y s, y - (x - 1) s²)`.
- Substituting `y = x t` and saturating by `x` (cancelling `x²`) gives
  `T = A[t] / (y - x t, x t³ - (x - 1))`.
These charts glue over `A` along `D(s) ≃ D(t)` via `s t = 1`. On the affine open
cover `{D(x - 1), D(x)}` of `Spec A`:
- Over `D(x - 1)`, `t` is a unit in the `t`-chart, so the full preimage is the
  `s`-chart, which is finite over `A[1/(x - 1)]`.
- Over `D(x)`, `s` is a unit in the `s`-chart, so the full preimage is the
  `t`-chart, which is finite over `A[1/x]`.
Over the full curve `Spec A`, however, the point `(x, y, t) = (1, 0, 0)` lies in
the `t`-chart outside `D(t) = D(s)`, and `s` satisfies no monic polynomial over `A`.
-/

noncomputable def sIdeal {R : Type} [CommRing R] (a b : R) : Ideal R[X] :=
  Ideal.span {C a - C b * X, C b - C (a - 1) * X ^ 2}

noncomputable def tIdeal {R : Type} [CommRing R] (a b : R) : Ideal R[X] :=
  Ideal.span {C b - C a * X, C a * X ^ 3 - C (a - 1)}

noncomputable abbrev S : Type := A[X] ⧸ sIdeal x y
noncomputable abbrev T : Type := A[X] ⧸ tIdeal x y

noncomputable def s : S := Ideal.Quotient.mk (sIdeal x y) X
noncomputable def t : T := Ideal.Quotient.mk (tIdeal x y) X

def finiteOn (f : A) (first second : ∀ {R : Type} [CommRing R], R → R → Ideal R[X]) : Prop :=
  let R := Localization.Away f
  let a := algebraMap A R x
  let b := algebraMap A R y
  IsUnit (Ideal.Quotient.mk (second a b) X) ∧ Module.Finite R (R[X] ⧸ first a b)

theorem main :
    Ideal.span ({x - 1, x} : Set A) = ⊤ ∧
    finiteOn (x - 1) sIdeal tIdeal ∧
    finiteOn x tIdeal sIdeal ∧
    (∃ e : Localization.Away s ≃ₐ[A] Localization.Away t,
      e (algebraMap S (Localization.Away s) s) * algebraMap T (Localization.Away t) t = 1) ∧
    ¬ IsIntegral A s := by
  sorry

end OMA.S_mo_37004_c3
