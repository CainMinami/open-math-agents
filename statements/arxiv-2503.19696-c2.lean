-- corrects: arxiv-2503.19696
import Mathlib

/-!
Fibonacci-like partitions and their associated piecewise-defined permutations, https://arxiv.org/abs/2503.19696
Jon Asier Bárcena-Petisco, Luis Martínez, María Merino, Juan Manuel Montoya, Antonio Vera-López
The question (Conjecture 6.3): let `q i j` be the least natural number not of the form `q i k + q l j - q l k` with `l < i`, `k < j`
(Algorithm 1). Is every row `i ≥ 1` a permutation of the natural numbers, and does every integer occur exactly once among the
`q i₁ j - q i₂ j`, `j = 0, 1, ...`, for all `1 ≤ i₁ < i₂`? This would give an infinite cyclic difference matrix, hence an
infinite orthogonal array.
Partial answer: (1) the matrix `q` is symmetric; (2) the `at most once` half holds: every row `i ≥ 1` is injective and so is every
difference of two rows, and row 1 is the identity (the paper notes these facts); (3) some matrix `d` of natural numbers,
built greedily column by column, does have both properties of the conjecture, so infinite cyclic difference matrices exist.
Still open here: that every natural number (every integer) does occur in the rows `i ≥ 2` (in the differences) of `q` itself; the
paper proves this for row 2 and its difference with row 1. We did not check whether (1) and (3) are in the literature.
The parent statement only treated the splitting of Beatty ranges.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2503_19696_c2

/-- The matrix of Algorithm 1 of the paper. -/
noncomputable def q (i j : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ (l : Fin i) (k : Fin j), (n : ℤ) ≠ (q i k : ℤ) + q l j - q l k}
termination_by (i, j)

theorem main :
    (∀ i j, q i j = q j i) ∧
    ((∀ i, 1 ≤ i → Function.Injective (q i)) ∧
      (∀ i₁ i₂, i₁ < i₂ → Function.Injective fun j => (q i₁ j : ℤ) - q i₂ j) ∧ ∀ j, q 1 j = j) ∧
    ∃ d : ℕ → ℕ → ℕ, (∀ i, Function.Bijective (d i)) ∧
      ∀ i₁ i₂, i₁ < i₂ → Function.Bijective fun j => (d i₁ j : ℤ) - d i₂ j := by sorry

end OMA.S_arxiv_2503_19696_c2
