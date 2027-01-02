-- corrects: oeis-a286666
import Mathlib

/-!
# A286666: consecutive positions of 0 in A286665 differ by 2 or 3

Source: https://oeis.org/A286666 (and https://oeis.org/A286665)
Credit: @pankajarm

A286666 (Clark Kimberling, May 13 2017): positions of 0 in A286665; complement of A286667.
The comments of the entry (read in the oeisdata copy on 2027-01-01) say:

  a(n) - a(n-1) is in {2,3} for n>=2. Conjecture: a(n)/n -> 1 + sqrt(2).
  This conjecture follows easily from the fact that (a(n)) is a Beatty sequence, see my comments
  in A286665. - Michel Dekking, Mar 11 2018

Earlier edition. The edition oeis-a286666 (statement by @rickmanelius, pull request 13266 of
lefttosolve2/open-math-agents; proof by @rickmanelius, pull request 13308, later proofs by
@matheusjunior, pull request 136277, and @gabriellignelli, pull request 274618, the one on main) states
only the Conjecture a(n)/n -> 1 + sqrt(2). Its docstring says that the remark a(n) - a(n-1) in {2,3}
for n >= 2 is not stated. This edition keeps that edition's definitions word for word and states the
remark, for every n >= 2. The Conjecture itself is not restated.

Earlier work. The review entry of the earlier edition (open review, pull request 13308) records that
the Conjecture was settled by Michel Dekking (2018): A286665 is a Sturmian word, the image of the Pell
word under psi_8 (0 -> 01, 1 -> 1), with the Beatty formula in the FORMULA section of A286665
(alpha = 2 - sqrt(2), rho = 3 - 2*sqrt(2)); see also arXiv 1705.08607. The remark is the entry's own
(unsigned) comment; gaps 2 and 3 of a Beatty sequence of slope 1 + sqrt(2) are classical, and I do not
claim the fact as new. I found no corrected edition and no Lean statement of the remark. The proof
here is direct: two Pell steps followed by psi_8 send 0 to 01011 and 1 to 01, so A286665 is a
concatenation of these two blocks, each beginning with 0, and in it every 0 is followed by 10 or 110.

Formalization notes (those of the earlier edition):
* A171588, the Pell word, is the fixed point of the morphism 0 -> 001, 1 -> 0. It is the limit
  of the words S(0) = 0, S(k+1) = image of S(k) under the morphism (`pellIter`). The function
  `pellMorph` sends every letter other than 0 to the word 0; only the letters 0 and 1 occur.
* A286665 is the {0->01}-transform of the Pell word (`psi`); `w i` is term i + 1 of A286665.
* `a n` is A286666(n) for n >= 1, the position counted from 1 of the n-th 0 in A286665; its values
  1, 3, 6, 8, 11, 13, 15, 18, 20, 23, ... match the data.
* The difference is taken in the integers, so no truncated subtraction occurs.
-/

namespace OMA.S_oeis_a286666_c2

/-- The Pell morphism 0 -> 001, 1 -> 0 (every letter other than 0 goes to 0). -/
def pellMorph : ℕ → List ℕ
  | 0 => [0, 0, 1]
  | _ => [0]

/-- S(0) = 0 and S(k+1) = image of S(k) under the Pell morphism; the Pell word is their limit. -/
def pellIter : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (pellIter k).flatMap pellMorph

/-- The {0->01}-transform letter by letter: 0 -> 01, 1 -> 1. -/
def psi : ℕ → List ℕ
  | 0 => [0, 1]
  | _ => [1]

/-- The {0->01}-transform of S(k); A286665 is the limit of these words. -/
def wIter (k : ℕ) : List ℕ := (pellIter k).flatMap psi

/-- A286665 counted from 0: `w i` is term i + 1 of A286665. -/
def w (i : ℕ) : ℕ := (wIter (i + 1)).getD i 0

/-- A286666(n) for n ≥ 1: the position, counted from 1, of the n-th 0 in A286665. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => w i = 0) (n - 1) + 1


/-- The remark of the entry: a(n) - a(n-1) is 2 or 3 for every n ≥ 2. -/
theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℤ) - a (n - 1) ∈ ({2, 3} : Set ℤ) := by
  sorry

end OMA.S_oeis_a286666_c2
