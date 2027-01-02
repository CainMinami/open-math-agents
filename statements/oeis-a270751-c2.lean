-- corrects: oeis-a270751
import Mathlib

/-!
https://oeis.org/A270751 and https://oeis.org/A270584
Mathar's identity follows by rescaling the greedy remainder. A270584 uses
Ceiling in its program and examples despite the word floor in its comment.
Both sequences use offset one. The invariant also certifies that the strict
greedy inequality never encounters a tie.
-/
namespace OMA.S_oeis_a270751_c2

noncomputable section

def r (n : ℕ) : ℝ := 1 / (n * Real.goldenRatio)

def choice (s : ℝ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ s + r n / m < 1}

def S : ℕ → ℝ
  | 0 => 0
  | n + 1 => S n + r (n + 1) / choice (S n) (n + 1)

def a (n : ℕ) := choice (S (n - 1)) n

def w (k : ℕ) : ℚ := 1 / (k + 1 : ℚ)

def f : ℕ → ℝ
  | 0 => Real.goldenRatio - 1
  | k + 1 => f k - (w (k + 1) : ℝ) / ⌈(w (k + 1) : ℝ) / f k⌉₊

def b (k : ℕ) := ⌈(w k : ℝ) / f (k - 1)⌉₊

theorem main :
    (∀ n : ℕ, 1 < n → a n = b (n - 1)) ∧
    ∀ k : ℕ, 0 < f k ∧ Irrational (f k) ∧
      Real.goldenRatio * (1 - S (k + 1)) = f k := by sorry

end
end OMA.S_oeis_a270751_c2
