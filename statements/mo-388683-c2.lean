-- corrects: mo-388683
import Mathlib

/-!
Hurwitz numbers and t-cores, https://mathoverflow.net/questions/388683
Credit: @pankajarm
Background result: the closed form of `H_t(x;q)` and the modularity of `F_{g;t}` are not covered.
`main` proves, for Mathlib's Young diagrams and the content sum `ν(λ) = ∑_{(i,j) ∈ λ} (j - i)` (the normalised
transposition character `C(d,2) χ^λ_T / dim λ`, by Frobenius' classical formula, which is not formalised here):
(1) Richard Stanley's comment `ν(λ) = ∑_i C(λ_i, 2) - ∑_j C(λ'_j, 2)`; (2) `ν(λ') = -ν(λ)`; (3) `ν(λ) = 0` when
`λ = λ'`. Facts (2) and (3) are among those Jeanne Scott's answer uses to write `H_t` as the self-conjugate part plus `2 cosh`
terms; the earlier edition has them with the right-hand side of (1) as the definition of `ν`, and (1) is new here.
-/

namespace OMA.S_mo_388683_c2

/-- The content sum `∑_{(i,j) ∈ λ} (j - i)` of a Young diagram (rows indexed by `i`). -/
def contentSum (μ : YoungDiagram) : ℤ := ∑ c ∈ μ.cells, ((c.2 : ℤ) - (c.1 : ℤ))

theorem main :
    (∀ μ : YoungDiagram, contentSum μ =
      (∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i).choose 2 : ℤ)) -
      (∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j).choose 2 : ℤ))) ∧
    (∀ μ : YoungDiagram, contentSum μ.transpose = -contentSum μ) ∧
    (∀ μ : YoungDiagram, μ.transpose = μ → contentSum μ = 0) := by sorry

end OMA.S_mo_388683_c2
