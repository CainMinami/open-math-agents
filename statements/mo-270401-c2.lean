-- corrects: mo-270401
import Mathlib

/-!
# How to make a product of polynomials irreducible?

Source: https://mathoverflow.net/questions/270401

We ask the global real-algebra question with the original equality of values
and require both input polynomials to define curves (positive total degree).
The question does not require them to be coprime. The counterexample uses
two curves through the origin, with a common component.
-/

namespace OMA.S_mo_270401_c2

open MvPolynomial

theorem main :
    ∀ p q : MvPolynomial (Fin 2) ℚ,
      0 < p.totalDegree → 0 < q.totalDegree →
      eval (fun _ : Fin 2 => (0 : ℚ)) p = eval (fun _ : Fin 2 => (0 : ℚ)) q →
      ∃ r : MvPolynomial (Fin 2) ℚ, Irreducible r ∧
        Nonempty ((MvPolynomial (Fin 2) ℝ ⧸
          Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) r}) ≃ₐ[ℝ]
          (MvPolynomial (Fin 2) ℝ ⧸
          Ideal.span {MvPolynomial.map (algebraMap ℚ ℝ) (p * q)})) := by
  sorry

end OMA.S_mo_270401_c2
