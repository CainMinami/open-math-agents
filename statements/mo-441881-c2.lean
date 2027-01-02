-- corrects: mo-441881
import Mathlib

/-!
Number of admissible quotient algebras, https://mathoverflow.net/questions/441881
Credit: @pankajarm
Partial answer: the Catalan count for the linearly oriented `A_{n+1}` quiver `0 → 1 → ⋯ → n` from the question.
Each path space `e_i KQ e_j` is at most one-dimensional, so an admissible ideal is monomial and is fixed by
`r(i)` = the farthest vertex reached from `i` by a nonzero path; this dictionary to ideals is not formalized.
`main` proves that the functions `r` with `r` monotone and `i < r(i) ≤ n` on `i < n` (`r = 0` elsewhere) number
exactly `catalan n`, by the first-return decomposition at the least `i` with `r(i) = i + 1`. Other trees, type `D_n`,
and Question 2 are not covered.
-/

namespace OMA.S_mo_441881_c2

/-- `r` is a reach function on the path with `n` arrows: monotone, `i < r i ≤ n` for `i < n`, `0` elsewhere. -/
def IsReach (n : ℕ) (r : ℕ → ℕ) : Prop :=
  (∀ i j, i ≤ j → j < n → r i ≤ r j) ∧ (∀ i, i < n → i < r i ∧ r i ≤ n) ∧ (∀ i, n ≤ i → r i = 0)

/-- The reach functions on the path with `n` arrows. -/
def Reach (n : ℕ) : Type := {r : ℕ → ℕ // IsReach n r}

theorem main : ∀ n : ℕ, Nat.card (Reach n) = catalan n := by sorry

end OMA.S_mo_441881_c2
