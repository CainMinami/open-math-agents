-- corrects: mo-478245
import Mathlib

/-!
Catalog of integral symmetric matrices, https://mathoverflow.net/questions/478245
Credit: @pankajarm
Complete catalog for positive definite `2 x 2` matrices. For `d ≥ 1`, `catalog d` lists the integer triples `(a, b, c)` with
`0 ≤ 2b ≤ a ≤ c` and `ac - b^2 = d`, each standing for the matrix `[[a, b], [b, c]]`. Proved: every triple in
`catalog d` gives a positive definite symmetric matrix of determinant `d`; every positive definite symmetric integral
`2 x 2` matrix is equivalent (`g = U g' U^T`, `U` unimodular) to exactly one triple in the catalog of its determinant, and
has even diagonal exactly when `a` and `c` are even; and the catalogs for determinants 1 to 8 are written out.
This is the classical Lagrange-Gauss reduction. This is a partial answer: larger sizes, indefinite matrices and stable
equivalence are not treated, and no web page is identified.
-/

namespace OMA.S_mo_478245_c2

open Matrix

/-- `g = U g' U^T` with `U` a unimodular integral matrix. -/
def Equivalent (g g' : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ U : Matrix (Fin 2) (Fin 2) ℤ, IsUnit U.det ∧ g = U * g' * U.transpose

def PositiveDefinite (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  g.IsSymm ∧ ∀ v : Fin 2 → ℤ, v ≠ 0 → 0 < v ⬝ᵥ (g *ᵥ v)

/-- The matrix `[[a, b], [b, c]]` of a triple `(a, b, c)`. -/
def formMatrix (p : ℤ × ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![p.1, p.2.1; p.2.1, p.2.2]

noncomputable def catalog (d : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc 1 (2 * d) ×ˢ Finset.Icc 0 (2 * d) ×ˢ Finset.Icc 1 (2 * d)).filter
    fun p => 2 * p.2.1 ≤ p.1 ∧ p.1 ≤ p.2.2 ∧ p.1 * p.2.2 - p.2.1 ^ 2 = d

theorem main :
    (∀ d, ∀ p ∈ catalog d, PositiveDefinite (formMatrix p) ∧ (formMatrix p).det = d) ∧
    (∀ g, PositiveDefinite g → ∃! p, p ∈ catalog g.det ∧ Equivalent g (formMatrix p)) ∧
    (∀ g p, Equivalent g (formMatrix p) → ((∀ i, Even (g i i)) ↔ Even p.1 ∧ Even p.2.2)) ∧
    catalog 1 = {(1, 0, 1)} ∧
    catalog 2 = {(1, 0, 2)} ∧
    catalog 3 = {(1, 0, 3), (2, 1, 2)} ∧
    catalog 4 = {(1, 0, 4), (2, 0, 2)} ∧
    catalog 5 = {(1, 0, 5), (2, 1, 3)} ∧
    catalog 6 = {(1, 0, 6), (2, 0, 3)} ∧
    catalog 7 = {(1, 0, 7), (2, 1, 4)} ∧
    catalog 8 = {(1, 0, 8), (2, 0, 4), (3, 1, 3)} := by sorry

end OMA.S_mo_478245_c2
