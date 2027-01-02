-- corrects: mo-37004
import Mathlib

namespace OMA.S_mo_37004_c2

abbrev A : Type :=
  MvPolynomial (Fin 2) ℂ ⧸
    Ideal.span {(MvPolynomial.X 1 ^ 3 - MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 0 - 1) :
      MvPolynomial (Fin 2) ℂ)}

noncomputable def x : A := Ideal.Quotient.mk _ (MvPolynomial.X 0)
noncomputable def y : A := Ideal.Quotient.mk _ (MvPolynomial.X 1)

open Polynomial

/-!
MathOverflow 37004 (xor2k), https://mathoverflow.net/questions/37004

We use the affine-cover definition of a finite morphism for the **whole**
strict transform of y³ = x²(x − 1) in the blow-up at the origin.
Substituting x = ys and cancelling y² gives y = s²(x − 1).
Substituting y = xt and cancelling x² gives xt³ = x − 1.
These are the two strict-transform charts, glued on D(s) = D(t) by st = 1.

For a principal open D(f) of the base we present both restricted charts
over A[1/f]. If t is a unit in the t-chart, that entire chart lies in
the overlap, so the s-chart is the full inverse image of D(f). The
symmetric criterion uses s. We require these unit assertions explicitly
along with module finiteness on a cover of the base. In particular the
second open includes (1,0), with t = 0.
-/

noncomputable def sIdeal {R : Type} [CommRing R] (a b : R) : Ideal R[X] :=
  Ideal.span {C a - C b * X, C b - C (a - 1) * X ^ 2}

noncomputable def tIdeal {R : Type} [CommRing R] (a b : R) : Ideal R[X] :=
  Ideal.span {C b - C a * X, C a * X ^ 3 - C (a - 1)}

def finiteOn (f : A) (first second : ∀ {R : Type} [CommRing R], R → R → Ideal R[X]) : Prop :=
  let R := Localization.Away f
  let a := algebraMap A R x
  let b := algebraMap A R y
  IsUnit (Ideal.Quotient.mk (second a b) X) ∧ Module.Finite R (R[X] ⧸ first a b)

theorem main :
    Ideal.span ({x - 1, x} : Set A) = ⊤ ∧
    finiteOn (x - 1) sIdeal tIdeal ∧ finiteOn x tIdeal sIdeal := by
  sorry

end OMA.S_mo_37004_c2
