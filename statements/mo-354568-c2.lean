-- corrects: mo-354568
import Mathlib

/-!
Chow form of closure of product of affine varieties given the chow forms of their closures, https://mathoverflow.net/questions/354568
Credit: @pankajarm
Partial answer: the case where X in A^n and Y in A^m are finite, over any field k, following Michel Hua's answer.
The Chow form of a finite X is R_X(u_0, u) = prod over x in X of (u_0 + u.x), here a polynomial in u_0 over k[u]. Proved:
(1) R_(X x Y)(u_0, u, v) = Res_z( R_X(z, u), R_Y(u_0 - z, v) ), so the Chow form of the product is the resultant of the two;
(2) for a in k^n and a_0 in k, R_X(a_0, a) = 0 exactly when some point x of X satisfies a_0 + a.x = 0;
(3) R_X determines X.
Left open here: X or Y of positive dimension, and a description of the closure of X x Y by projective operations.
-/

namespace OMA.S_mo_354568_c2

open Polynomial

/-- The linear form u.x = sum of x_i u_i, as a polynomial in the variables u. -/
noncomputable def linForm {k ι : Type} [Field k] [Fintype ι] (x : ι → k) : MvPolynomial ι k :=
  ∑ i, MvPolynomial.C (x i) * MvPolynomial.X i

/-- The Chow form of a finite set of points of affine space; the polynomial variable is u_0. -/
noncomputable def chow {k ι : Type} [Field k] [Fintype ι] (S : Finset (ι → k)) :
    (MvPolynomial ι k)[X] :=
  ∏ x ∈ S, (X + C (linForm x))

/-- The product X x Y in the affine space with coordinates ι ⊕ κ. -/
def prodSet {k ι κ : Type} [Field k] [Fintype ι] [Fintype κ] [DecidableEq (ι ⊕ κ → k)]
    (S : Finset (ι → k)) (T : Finset (κ → k)) : Finset (ι ⊕ κ → k) :=
  (S ×ˢ T).image fun p => Sum.elim p.1 p.2

/-- R_X(z, u) as a polynomial in z with coefficients in k[u, v][u_0]. -/
noncomputable def inZ {k ι κ : Type} [Field k] [Fintype ι] (S : Finset (ι → k)) :
    (MvPolynomial (ι ⊕ κ) k)[X][X] :=
  ((chow S).map (MvPolynomial.rename Sum.inl : MvPolynomial ι k →ₐ[k] _).toRingHom).map C

/-- R_Y(u_0 - z, v) as a polynomial in z with coefficients in k[u, v][u_0]. -/
noncomputable def inShift {k ι κ : Type} [Field k] [Fintype κ] (T : Finset (κ → k)) :
    (MvPolynomial (ι ⊕ κ) k)[X][X] :=
  (((chow T).map (MvPolynomial.rename Sum.inr : MvPolynomial κ k →ₐ[k] _).toRingHom).map C).comp
    (C X - X)

theorem main :
    (∀ (k ι κ : Type) [Field k] [Fintype ι] [Fintype κ] [DecidableEq (ι ⊕ κ → k)]
      (S : Finset (ι → k)) (T : Finset (κ → k)),
      chow (prodSet S T) = resultant (inZ (κ := κ) S) (inShift (ι := ι) T)) ∧
    (∀ (k ι : Type) [Field k] [Fintype ι] (S : Finset (ι → k)),
      (∀ (a₀ : k) (a : ι → k), MvPolynomial.eval a ((chow S).eval (MvPolynomial.C a₀)) = 0 ↔
        ∃ x ∈ S, a₀ + ∑ i, a i * x i = 0) ∧
      (∀ S' : Finset (ι → k), chow S = chow S' → S = S')) := by sorry

end OMA.S_mo_354568_c2
