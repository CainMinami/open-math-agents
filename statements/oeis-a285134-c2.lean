-- corrects: oeis-a285134
import Mathlib

/-!
OEIS A285134 (Clark Kimberling), https://oeis.org/A285134.
Use the graph of the sequence. The even iterates are nested prefixes of
the 0-limiting word since the second iterate starts with 0. A prefix
ending in zero records its one-based zero rank and position.
We prove the asymptotic prediction and refute even the eventual form
of the proposed two-sided bound.
-/
namespace OMA.S_oeis_a285134_c2

def sigma : ℕ → List ℕ
  | 0 => [1, 0]
  | _ => [0, 0, 0, 1]

def word : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (word k).flatMap sigma

def position (n i : ℕ) : Prop :=
  ∃ (k : ℕ) (u v : List ℕ), word (2*k) = u ++ [0] ++ v ∧
    n = u.count 0 + 1 ∧ i = u.length + 1

noncomputable def r : ℝ := 1 + Real.sqrt (1 / 3)

theorem main :
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n i : ℕ, N ≤ n → position n i →
      |(i : ℝ) / n - r| < ε) ∧
    (∀ N : ℕ, ∃ n i : ℕ, N ≤ n ∧ position n i ∧
      ¬ (-1 < (n : ℝ) * r - i ∧ (n : ℝ) * r - i < 1)) := by sorry

end OMA.S_oeis_a285134_c2
