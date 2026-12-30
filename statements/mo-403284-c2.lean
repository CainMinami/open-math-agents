-- corrects: mo-403284
import Mathlib

/-! Source: https://mathoverflow.net/questions/403284

What was corrected (issue #347803): the question defines f to be practically reducible if some
polynomials u_1, ..., u_n make f(u_1, ..., u_n) geometrically reducible. In the comments Joachim
König writes "I assume you mean that the u_i should at least be algebraically independent", and
the asker (Stanley Yao Xiao) replies that "certainly algebraic independence sounds reasonable".
The original edition allowed any substitution.
This edition adds `AlgebraicIndependent K u` to the existential; nothing else is changed. -/

namespace OMA.S_mo_403284_c2

/-- Every nonconstant polynomial admits an algebraically independent polynomial substitution
making it geometrically reducible. Thus neither practical irreducibility nor its algebraic
version holds on any nonempty open locus of positive-degree polynomials. -/
theorem main : ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (_ : 2 ≤ n)
    (f : MvPolynomial (Fin n) K),
    (∀ c : K, f ≠ MvPolynomial.C c) →
      ∃ u : Fin n → MvPolynomial (Fin n) K, AlgebraicIndependent K u ∧
        let v := MvPolynomial.map (algebraMap K (AlgebraicClosure K))
          (MvPolynomial.eval₂Hom MvPolynomial.C u f)
        v ≠ 0 ∧ ¬ IsUnit v ∧ ¬ Irreducible v := by sorry

end OMA.S_mo_403284_c2
