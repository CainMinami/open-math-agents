import OMAStatements.S_arxiv_2112_12676

/-!
# Ordinary LLT (`r = 1`) vs. Multi-Color Cumulant (`r ≥ 2`) Reduction for `arxiv-2112.12676`

Splits Dołęga–Kowalski's Schur-positivity conjecture for cospin LLT cumulants into:
- `H1`: the single-color case `r = 1` (ordinary cospin LLT Schur positivity, where `(X - 1)^0 = 1`),
- `H2`: the genuine multi-color cumulant case `r ≥ 2`.
-/

open OMA.S_arxiv_2112_12676

namespace OMA.R_arxiv_2112_12676_R1

/-- Single-color case (`r = 1`): ordinary cospin LLT Schur positivity. -/
def H1 : Prop :=
  ∀ (m : ℕ) (shapes : Fin m → SkewShape) (color : Fin m → Fin 1),
    Function.Surjective color →
    ∃ coeff : YoungDiagram →₀ Polynomial ℕ,
      (∀ shape ∈ coeff.support, shape.card = (selectedCells shapes Finset.univ).card) ∧
      ∀ k : ℕ, cumulantNumerator shapes color k = schurExpansion coeff k

/-- Multi-color cumulant case (`r ≥ 2`): Schur positivity of cospin LLT cumulants. -/
def H2 : Prop :=
  ∀ (m r : ℕ) (shapes : Fin m → SkewShape) (color : Fin m → Fin r),
    2 ≤ r → Function.Surjective color →
    ∃ coeff : YoungDiagram →₀ Polynomial ℕ,
      (∀ shape ∈ coeff.support, shape.card = (selectedCells shapes Finset.univ).card) ∧
      ∀ k : ℕ, cumulantNumerator shapes color k =
        MvPolynomial.C ((Polynomial.X - 1) ^ (r - 1)) * schurExpansion coeff k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2112_12676.main := by
  intro h1 h2 m r shapes color hr hsurj
  by_cases hr1 : r = 1
  · subst hr1
    obtain ⟨coeff, hcard, hEq⟩ := h1 m shapes color hsurj
    refine ⟨coeff, hcard, fun k => ?_⟩
    simpa only [Nat.sub_self, pow_zero, map_one, one_mul] using hEq k
  · exact h2 m r shapes color (by omega) hsurj

end OMA.R_arxiv_2112_12676_R1
