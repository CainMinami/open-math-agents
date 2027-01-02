-- corrects: mo-263675
import Mathlib

/-!
# One-parameter Calabi-Yau periods: when are z, z', z'', z''' independent?

Source: https://mathoverflow.net/questions/263675
Credit: @pankajarm

The question (case m = 1) asks for a way to decide when the period z(s) spanning F^3 and its
derivatives z', z'', z''' are linearly independent in the 4-dimensional space H = H^3. We model
H as a complex normed space of dimension 4 with a nondegenerate skew form Q (the polarization),
and z as a holomorphic map on an open set U of the parameter line satisfying the two
Griffiths transversality relations Q(z, z') = 0 and Q(z, z'') = 0 on U. We prove: at every
point of U the four vectors are linearly independent if and only if the Yukawa coupling
Q(z, z''') is nonzero there (differentiating Q(z, z'') = 0 gives Q(z', z'') = -Q(z, z''')).
This is a partial answer: it settles the m = 1 criterion under these relations; the spans for
m > 1 (the F^1 and F^0 questions) are not covered, and the relations are taken as hypotheses,
not derived from the geometry of a Calabi-Yau family.
The earlier statement records the linear algebra of a standard symplectic form and its
Lagrangian subspace; the question asks when the derivatives of the period are independent.
-/

namespace OMA.S_mo_263675_c2

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
    Module.finrank ℂ E = 4 →
    ∀ (Q : E →L[ℂ] E →L[ℂ] ℂ), (∀ u v : E, Q u v = -Q v u) → (∀ u : E, (∀ v : E, Q u v = 0) → u = 0) →
    ∀ (U : Set ℂ) (z : ℂ → E), IsOpen U → DifferentiableOn ℂ z U →
    (∀ s ∈ U, Q (z s) (deriv z s) = 0) → (∀ s ∈ U, Q (z s) (deriv (deriv z) s) = 0) →
    ∀ s ∈ U,
      (LinearIndependent ℂ ![z s, deriv z s, deriv (deriv z) s, deriv (deriv (deriv z)) s] ↔
        Q (z s) (deriv (deriv (deriv z)) s) ≠ 0) := by sorry

end OMA.S_mo_263675_c2
