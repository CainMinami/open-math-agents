-- corrects: mo-425806
import Mathlib

/-!
Is counting Latin squares #P-complete? https://mathoverflow.net/questions/425806 (asked by Rebecca J. Stones)
Credit: @pankajarm
This is a partial answer: the exact link between Latin rectangles of every size and permanents of (0,1)-matrices, which
the question mentions; the complexity class of counting Latin squares itself is not settled. For a `k × n` Latin rectangle
`R` let `avail R` be the (0,1)-matrix with entry 1 at (symbol `s`, column `c`) when `s` is missing from column `c`.
(1) The number of rows that extend `R` to a `(k+1) × n` Latin rectangle is the permanent of `avail R`, and every row and
column of `avail R` has sum `n - k`.
(2) Conversely every (0,1)-matrix with all row and column sums `n - k` is `avail R` for some `k × n` Latin rectangle `R`
(D. König's theorem on regular bipartite graphs). So counting one-row extensions and computing permanents of regular
(0,1)-matrices are the same counting problem.
(3) The number of `(k+1) × n` Latin rectangles is the sum of these permanents over all `k × n` Latin rectangles.
(4) For `k < n` at least one extension exists (M. Hall, 1945).
The earlier formal version only counted the two Latin squares of order 2.
-/

namespace OMA.S_mo_425806_c2

/-- `R` is a `k × n` Latin rectangle: no symbol is repeated in a row or in a column. -/
def IsLatinRect {k n : ℕ} (R : Fin k → Fin n → Fin n) : Prop :=
  (∀ i, Function.Injective (R i)) ∧ ∀ c, Function.Injective fun i => R i c

/-- Entry 1 at `(s, c)` when the symbol `s` does not occur in column `c` of `R`, and 0 otherwise. -/
def avail {k n : ℕ} (R : Fin k → Fin n → Fin n) : Matrix (Fin n) (Fin n) ℕ :=
  fun s c => if ∀ i, R i c ≠ s then 1 else 0

open Classical in
theorem main : ∀ k n : ℕ,
    (∀ R : Fin k → Fin n → Fin n, IsLatinRect R →
      (Finset.univ.filter fun r : Fin n → Fin n => IsLatinRect (Matrix.vecCons r R)).card =
        (avail R).permanent ∧
      (∀ s, ∑ c, avail R s c + k = n) ∧ (∀ c, ∑ s, avail R s c + k = n)) ∧
    (∀ M : Matrix (Fin n) (Fin n) ℕ, (∀ s c, M s c = 0 ∨ M s c = 1) →
      (∀ s, ∑ c, M s c + k = n) → (∀ c, ∑ s, M s c + k = n) →
      ∃ R : Fin k → Fin n → Fin n, IsLatinRect R ∧ avail R = M) ∧
    ((Finset.univ.filter fun R : Fin (k + 1) → Fin n → Fin n => IsLatinRect R).card =
      ∑ R ∈ Finset.univ.filter (fun R : Fin k → Fin n → Fin n => IsLatinRect R),
        (avail R).permanent) ∧
    (k < n → ∀ R : Fin k → Fin n → Fin n, IsLatinRect R →
      ∃ r : Fin n → Fin n, IsLatinRect (Matrix.vecCons r R)) := by sorry

end OMA.S_mo_425806_c2
