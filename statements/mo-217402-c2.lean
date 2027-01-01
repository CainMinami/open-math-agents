-- corrects: mo-217402
import Mathlib

/-!
https://mathoverflow.net/questions/217402

For a system E and expressions P required to take prime values (irreducible
values over K[y] for a field K), test one p in P at a time. Start with
J = (E, p). Membership tests in the source polynomial ring can be performed
by Gröbner reduction over a computable field for finite input.
If a*b belongs to J, branch by adjoining a or b to J. Each branch records
divisibility by the chosen prime, not equality to zero in the target.
Close a branch when 1 belongs to J. In a domain, also close it if
p = a*b modulo the equations with a,b both in J, since neither image
can be a unit. For instance p = x² splits on x*x and closes this way. The joint ideal of several prime
values need not even be proper.

The first conclusion gives the exact multiplier equation for any consequence
modulo p. The second gives a sufficient infeasibility test by finite trees.
For the motivating system, q*n belongs to (E,f) and both branches close
by the two Bézout equations. No completeness of the test is asserted.
-/

namespace OMA.S_mo_217402_c2

inductive ClosedTree {A : Type} [CommRing A]
    (F : Set (A × A)) : Ideal A → Prop
  | unit {J : Ideal A} (h : (1 : A) ∈ J) : ClosedTree F J
  | factors {J : Ideal A} (a b : A) (hf : (a,b) ∈ F)
      (ha : a ∈ J) (hb : b ∈ J) : ClosedTree F J
  | split {J : Ideal A} (a b : A) (h : a * b ∈ J)
      (left : ClosedTree F (J ⊔ Ideal.span {a}))
      (right : ClosedTree F (J ⊔ Ideal.span {b})) : ClosedTree F J

theorem main : ∀ (K R : Type) [CommRing K] [CommRing R] (n : ℕ)
    (E P : Set (MvPolynomial (Fin n) K)),
    (∀ (φ : MvPolynomial (Fin n) K →+* R), (∀ e ∈ E, φ e = 0) →
      ∀ p ∈ P, ∀ g ∈ Ideal.span (insert p E), ∃ m : R, φ g = φ p * m) ∧
    ((∃ p ∈ P, ClosedTree
        {ab | IsDomain R ∧ p - ab.1 * ab.2 ∈ Ideal.span E}
        (Ideal.span (insert p E))) →
      ¬ ∃ φ : MvPolynomial (Fin n) K →+* R,
        (∀ e ∈ E, φ e = 0) ∧ (∀ p ∈ P, Prime (φ p))) := by sorry

end OMA.S_mo_217402_c2
