-- corrects: mo-509819
import Mathlib

/-!
The constructive Hilbert basis theorem and Gröbner bases, https://mathoverflow.net/questions/509819
Credit: @pankajarm
This is a partial answer: it compares the two kinds of bases, for one variable over any commutative ring `R`.
The usual proof of the Hilbert basis theorem collects a set `G` in an ideal `I` of `R[x]` such that the leading
coefficient of each `f ∈ I` is an `R`-combination of leading coefficients of members of `G` of degree at most `deg f`.
`main` proves for `G ⊆ I`: this is equivalent to `G` being a Gröbner basis (the leading terms of `G` generate the ideal
of leading terms of `I`), and equivalent to every `f ∈ I` having a standard representation `f = ∑ h_g g` with
`deg h_g + deg g ≤ deg f`; such a `G` generates `I`, but some generating sets in `ℚ[x]` are not such bases; and `R` is
Noetherian exactly when every ideal of `R[x]` has a finite basis of this kind. The running times of the algorithms, the
iteration to several variables, syzygies and ideal intersections are not covered. Here the zero polynomial has degree 0.
-/

open Polynomial

namespace OMA.S_mo_509819_c2

/-- The property produced by the proof of the Hilbert basis theorem. -/
def IsHilbertBasis {R : Type} [CommRing R] (I : Ideal R[X]) (G : Set R[X]) : Prop :=
  ∀ f ∈ I, f.leadingCoeff ∈ Ideal.span (leadingCoeff '' {g ∈ G | g.natDegree ≤ f.natDegree})

/-- The leading term `a x^d` of a polynomial of degree `d` with leading coefficient `a`. -/
noncomputable def leadTerm {R : Type} [CommRing R] (f : R[X]) : R[X] :=
  monomial f.natDegree f.leadingCoeff

/-- Gröbner basis: the leading terms of `G` generate the ideal of leading terms of `I`. -/
def IsGroebnerBasis {R : Type} [CommRing R] (I : Ideal R[X]) (G : Set R[X]) : Prop :=
  Ideal.span (leadTerm '' (I : Set R[X])) = Ideal.span (leadTerm '' G)

/-- Every `f ∈ I` is a combination of members of `G` in which no product exceeds the degree of `f`. -/
def HasStandardRepresentations {R : Type} [CommRing R] (I : Ideal R[X]) (G : Set R[X]) : Prop :=
  ∀ f ∈ I, ∃ h : R[X] →₀ R[X], (∀ g ∈ h.support, g ∈ G ∧ (h g).natDegree + g.natDegree ≤ f.natDegree) ∧
    f = h.sum fun g q => q * g

theorem main :
    (∀ (R : Type) [CommRing R] (I : Ideal R[X]) (G : Set R[X]), G ⊆ I →
      (IsHilbertBasis I G ↔ IsGroebnerBasis I G) ∧
      (IsGroebnerBasis I G ↔ HasStandardRepresentations I G) ∧
      (IsGroebnerBasis I G → Ideal.span G = I)) ∧
    (∃ G : Set ℚ[X], G.Finite ∧ ¬ IsGroebnerBasis (Ideal.span G) G) ∧
    (∀ (R : Type) [CommRing R], IsNoetherianRing R ↔
      ∀ I : Ideal R[X], ∃ G : Set R[X], G.Finite ∧ G ⊆ I ∧ IsGroebnerBasis I G) := by sorry

end OMA.S_mo_509819_c2
