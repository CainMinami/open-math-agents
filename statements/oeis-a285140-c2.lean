-- corrects: oeis-a285140
import Mathlib

/-!
OEIS A285140, Clark Kimberling (2017), https://oeis.org/A285140
and https://oeis.org/A285139 (OEIS Foundation, CC BY-SA 4.0).

False denotes 0. The even iterates form nested prefixes of the 0-limiting
word since the second iterate begins with 0. Thus a finite occurrence in
any such prefix certifies an occurrence in the limit. Both the zero rank
and the letter position count from one, as in the published data 1,2,4,6,7,8.
We state the original conjecture using the graph of the sequence.
-/

namespace OMA.S_oeis_a285140_c2

def substWord (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false, false, true, false] else [true, false]

def word (k : ℕ) : List Bool := substWord^[2 * k] [false]

def IsPosition (n p : ℕ) : Prop :=
  ∃ (k : ℕ) (u v : List Bool), word k = u ++ (false :: v) ∧
    n = u.count false + 1 ∧ p = u.length + 1

theorem main : ∀ n p : ℕ, 1 ≤ n → IsPosition n p →
    -1 < (n : ℝ) * ((3 + Real.sqrt 3) / 3) - p ∧
      (n : ℝ) * ((3 + Real.sqrt 3) / 3) - p < 1 := by sorry

end OMA.S_oeis_a285140_c2
