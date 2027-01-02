-- corrects: oeis-a000382
import Mathlib

/-!
A000382 describes its terms as column four of A008305 divided by four.
We test the conjecture from n = 8, the first index after the listed
initial terms 6, 11, 20, 36. The listed 65 at index 8 conflicts with
the combinatorial interpretation.
https://oeis.org/A000382
https://oeis.org/A008305
-/

namespace OMA.S_oeis_a000382_c2

/-- Count completions on rows 0 through r-1, with occupied columns encoded
by the set bits of used. Process row i in descending order. Each branch
assigns one of its four cyclic targets, rejecting repeated columns.
For n ≥ 4 the targets are distinct, so each allowed permutation gives
exactly one complete branch and every complete branch is a bijection. -/
def completions (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | i + 1, used =>
    let branch := fun d : ℕ =>
      let j := (i + d) % n
      if used.testBit j then 0 else completions n i (used + 2 ^ j)
    branch 0 + branch 1 + branch 2 + branch 3

/-- Fourth column of A008305 divided by four, on its domain n ≥ 4. -/
def a (n : ℕ) : ℚ := (completions n n 0 : ℚ) / 4

theorem main :
    ∀ n : ℕ, 8 ≤ n → a n = a (n - 1) + a (n - 2) + a (n - 3) - 2 := by sorry

end OMA.S_oeis_a000382_c2
