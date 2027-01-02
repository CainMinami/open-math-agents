import OMAStatements.S_arxiv_2306_07378_c2
import Mathlib

namespace KC1Painleve

open MvPolynomial

lemma pderiv_two (i : Fin 8) : pderiv i (2 : MvPolynomial (Fin 8) ℚ) = 0 := by
  rw [← map_ofNat C 2, pderiv_C]

end KC1Painleve

open MvPolynomial OMA.S_arxiv_2306_07378_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_07378_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply MvPolynomial.funext; intro v
    simp only [L, Matrix.det_fin_two_of, Ham1, Ham2, lam, x2, x3, y2, y3, t0, t1, t2, map_add,
      map_sub, map_mul, map_neg, map_pow, eval_X, eval_C, map_ofNat]
    ring
  · intro i j
    fin_cases i <;> fin_cases j <;>
    (constructor <;>
     (apply MvPolynomial.funext; intro v
      simp [L, A1, A2, lam, x2, x3, y2, y3, t0, t1, t2, pderiv_X, Pi.single_apply,
        Derivation.leibniz, Derivation.leibniz_pow, KC1Painleve.pderiv_two]
      try ring))
  · intro i j
    fin_cases i <;> fin_cases j <;>
    (apply MvPolynomial.funext; intro v
     simp [L, A1, Ham1, flow, lam, x2, x3, y2, y3, t0, t1, t2, pderiv_X, Pi.single_apply,
       Derivation.leibniz, Derivation.leibniz_pow, Matrix.mul_apply, Fin.sum_univ_two,
       KC1Painleve.pderiv_two]
     ring)
  · intro i j
    fin_cases i <;> fin_cases j <;>
    (apply MvPolynomial.funext; intro v
     simp [L, A2, Ham2, flow, lam, x2, x3, y2, y3, t0, t1, t2, pderiv_X, Pi.single_apply,
       Derivation.leibniz, Derivation.leibniz_pow, Matrix.mul_apply, Fin.sum_univ_two,
       KC1Painleve.pderiv_two]
     ring)
