-- corrects: arxiv-2103.07411
import Mathlib

/-!
# Points with distinct `ℙ¹` coordinates impose independent conditions in bidegree `(r - 1, 0)`

Source: https://arxiv.org/abs/2103.07411
Credit: @pankajarm; Simon Telen and Nick Vannieuwenhoven (the paper), whose regularity is read off the
Hilbert function of the points on `ℙᵐ × ℙⁿ`.

Partial answer, the case `m = 1` in the single bidegree `(r - 1, 0)`. For `r` points `(xᵢ, yᵢ)` of `ℙ¹ × ℙⁿ`
(coordinate vectors, `yᵢ` arbitrary) whose `ℙ¹` coordinates are pairwise distinct, every vector of `r` values
is attained by evaluating some bihomogeneous polynomial of bidegree `(r - 1, 0)` at the points, built from
products of linear forms through the other points; so the evaluation map is onto and the Hilbert function in
that bidegree is `r`. The conjectured general formula for the multigraded regularity is not covered.
-/

namespace OMA.S_arxiv_2103_07411_c2

/-- The bigrading: first-block variables have degree `(1, 0)`, second-block ones `(0, 1)`. -/
def blockWeight {m n : ℕ} : Fin m ⊕ Fin n → ℕ × ℕ :=
  Sum.elim (fun _ => (1, 0)) (fun _ => (0, 1))

theorem main : ∀ (n r : ℕ) (x : Fin r → Fin 2 → ℂ) (y : Fin r → Fin (n + 1) → ℂ),
    (∀ i j, i ≠ j → x i 0 * x j 1 - x i 1 * x j 0 ≠ 0) →
    ∀ v : Fin r → ℂ, ∃ p : MvPolynomial (Fin 2 ⊕ Fin (n + 1)) ℂ,
      p.IsWeightedHomogeneous blockWeight (r - 1, 0) ∧
      ∀ i, MvPolynomial.eval (Sum.elim (x i) (y i)) p = v i := by
  sorry

end OMA.S_arxiv_2103_07411_c2
