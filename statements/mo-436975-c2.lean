-- corrects: mo-436975
import Mathlib

/-!
Source: https://mathoverflow.net/questions/436975 (Determinantal variety).

The Hermitian matrices form a real vector space. Restricting the real and
imaginary parts of the (r+1)-minors gives real algebraic determinantal loci.
For a study of these loci see A. Conca, D. Edidin, M. Hering and C. Vinzant,
"An algebraic characterization of injectivity in phase retrieval",
https://arxiv.org/abs/1312.0158, §3, especially Proposition 3.3 and its proof.
They use the Hermitian rank-at-most-two locus in a real incidence problem
and pass to complex matrices via symmetric and skew-symmetric coordinates.

We give a geometric answer for every rank bound. In the complex affine
space of matrices, the Hermitian part of the determinantal variety is
Zariski dense in it. We express this by equality of vanishing ideals in
the complex polynomial ring on matrix entries. This concerns polynomials
in the entries alone, without adjoining their complex conjugates.
-/

namespace OMA.S_mo_436975_c2

/-- The Hermitian locus and the full determinantal variety have the same
complex polynomial equations. -/
theorem main : ∀ (n r : ℕ) (p : MvPolynomial (Fin n × Fin n) ℂ),
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian → A.rank ≤ r →
      MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0) ↔
    (∀ A : Matrix (Fin n) (Fin n) ℂ, A.rank ≤ r →
      MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0) := by sorry

end OMA.S_mo_436975_c2
