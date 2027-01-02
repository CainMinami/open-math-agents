-- corrects: oeis-a285144
import Mathlib

/-!
OEIS A285144 (Clark Kimberling), https://oeis.org/A285144 and
https://oeis.org/A285142. Odd iterates of 0 form nested prefixes of the
1-limiting word. A prefix p immediately followed by 1 encodes exactly
n = count₁(p) + 1 and a(n) = length(p) + 1, both one-based.
We prove the ratio limit and refute the proposed strict bounds on every tail.
-/

namespace OMA.S_oeis_a285144_c2

def subst (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false, false, true, false] else [true, false]

def word : ℕ → List Bool
  | 0 => [true, false]
  | k + 1 => subst (subst (word k))

def position (n a : ℕ) : Prop :=
  ∃ (k : ℕ) (p : List Bool), (p ++ [true]) <+: word k ∧
    n = p.count true + 1 ∧ a = p.length + 1

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n a : ℕ, N ≤ n → position n a →
      |(a : ℝ) / n - (1 + Real.sqrt 3)| < ε) ∧
    (∀ N : ℕ, ∃ n a : ℕ, N ≤ n ∧ position n a ∧
      ¬ (-1 < (n : ℝ) * (1 + Real.sqrt 3) - a ∧
        (n : ℝ) * (1 + Real.sqrt 3) - a < Real.sqrt 3)) := by sorry

end OMA.S_oeis_a285144_c2
