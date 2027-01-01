-- corrects: oeis-a285141
import Mathlib

/-!
Clark Kimberling, OEIS A285139 and A285141 (OEIS Foundation, CC BY-SA 4.0).
https://oeis.org/A285139 and https://oeis.org/A285141

The even iterates starting at 0 form nested prefixes since the second
iterate starts with 0. Each substitution at least doubles the length
and supplies one 1 per input letter, so every positive rank occurs.
We state the bound using the graph of the sequence, with both ranks
and positions starting at 1.
-/
namespace OMA.S_oeis_a285141_c2

def substWord (w : List Bool) : List Bool :=
  w.flatMap fun b => if b then [false, false, true, false] else [true, false]

def evenWord : ℕ → List Bool
  | 0 => [false]
  | k + 1 => substWord (substWord (evenWord k))

/-- The n-th one in the limiting word occupies position i exactly when
a prefix of length i ending in that one persists in all late even iterates. -/
def A285141 (n i : ℕ) : Prop :=
  ∃ p : List Bool, p.length + 1 = i ∧ p.count true + 1 = n ∧
    ∃ K : ℕ, ∀ k ≥ K, ∃ t : List Bool, evenWord k = p ++ (true :: t)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ i : ℕ, A285141 n i →
    -1 < (n : ℝ) * (1 + Real.sqrt 3) - i ∧
    (n : ℝ) * (1 + Real.sqrt 3) - i < 1 := by sorry

end OMA.S_oeis_a285141_c2
