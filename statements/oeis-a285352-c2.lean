-- corrects: oeis-a285352
import Mathlib

/-!
OEIS A285352 and A284932, Clark Kimberling, OEIS Foundation, CC BY-SA 4.0.
https://oeis.org/A285352 and https://oeis.org/A284932

The published Mathematica program uses Position[st, 0] with one-based positions.
The listed positions begin 1, 2, 5, 7, 8. We retain the printed conjecture
including its decimal prefix. The word is specified by convergence of every
finite prefix of the iterates. The position function must locate a zero with
exactly n-1 preceding zeros. Existence is included so no default values for
missing letters or missing occurrences enter the assertion.
-/

namespace OMA.S_oeis_a285352_c2

open Filter Topology

def step : List ℕ → List ℕ
  | 0 :: 0 :: xs => 0 :: 0 :: 1 :: step xs
  | 1 :: xs => 1 :: 0 :: step xs
  | x :: xs => x :: step xs
  | [] => []

def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (iter k)

def IsWord (w : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᶠ j in atTop, (iter j).take k = List.ofFn (fun i : Fin k => w i.val)

def ZeroPositions (w a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    1 ≤ a n ∧ w (a n - 1) = 0 ∧
    ((Finset.range (a n - 1)).filter (fun i => w i = 0)).card = n - 1

theorem main : ∃ (w a : ℕ → ℕ) (m : ℝ),
    IsWord w ∧ ZeroPositions w a ∧ (0.55 ≤ m ∧ m < 0.56) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by sorry

end OMA.S_oeis_a285352_c2
