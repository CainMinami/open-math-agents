-- corrects: oeis-a285138
import Mathlib

/-!
OEIS A285138 (Clark Kimberling), https://oeis.org/A285138
The odd iterates of 0 form nested prefixes of A285136. A position is
specified by the prefix strictly before its 1. Both indices start at one.
We ask for the ratio limit and whether the proposed strict bounds hold
eventually, allowing any finite set of initial exceptions.
-/
namespace OMA.S_oeis_a285138_c2

def sigma (b : Bool) : List Bool :=
  if b then [false,false,false,true] else [true,false]

def step (w : List Bool) := w.flatMap sigma

def word : ℕ → List Bool
  | 0 => step [false]
  | k+1 => step (step (word k))

def Position (n p : ℕ) : Prop :=
  ∃ k u v, word k = u ++ true :: v ∧ n = u.count true + 1 ∧ p = u.length + 1

noncomputable def r : ℝ := 1 + Real.sqrt 3

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃! p, Position n p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n p : ℕ, N ≤ n → Position n p →
      |(p : ℝ) / n - r| < ε) ∧
    ¬ (∃ N : ℕ, ∀ n p : ℕ, N ≤ n → Position n p →
      -1 < (n : ℝ) * r - p ∧ (n : ℝ) * r - p < Real.sqrt 3) := by sorry

end OMA.S_oeis_a285138_c2
