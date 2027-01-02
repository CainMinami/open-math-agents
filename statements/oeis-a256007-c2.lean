-- corrects: oeis-a256007
import Mathlib

/-!
# OEIS A256007

Source https://oeis.org/A256007 (OEIS Foundation, CC BY-SA 4.0).
This edition includes Clark Kimberling's bounded-orbit conjecture and both
of Colin Barker's formulas. The positive Fibonacci values start at F₂ = F₁ = 1.
The two inequalities below express |n + 1 - 2F| ≤ 1 without truncated subtraction.

The sequence is specified by its strict increase and exact range, indexed from zero.
The ordinary generating function identity is cleared of its denominator, which
has constant term 1 and factors as (X - 1)(X² + X + 1)(X⁶ + X³ - 1).
-/

namespace OMA.S_oeis_a256007_c2

def good (n : ℕ) : Prop :=
  ∃ i : ℕ, 2 * Nat.fib (i + 2) ≤ n + 2 ∧ n ≤ 2 * Nat.fib (i + 2)

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def step (n : ℕ) : ℕ :=
  if n % 2 = 1 then ⌊(n : ℝ) * phi⌋₊ else ⌊(n : ℝ) / phi⌋₊

def bounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ k : ℕ, step^[k] n ≤ B

open PowerSeries

theorem main :
    (∀ n : ℕ, bounded n ↔ good n) ∧
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, good n ↔ n ∈ Set.range a) ∧
      (∀ n : ℕ, 12 < n → (a n : ℤ) = 2 * (a (n - 3) : ℤ) - (a (n - 9) : ℤ)) ∧
      (PowerSeries.mk (fun n => (a n : ℤ))) * (1 - 2 * X^3 + X^9) =
        X + 2 * X^2 + 3 * X^3 + 2 * X^4 + X^5 - X^8 - 2 * X^9 - X^10 - X^11 - X^12 := by
  sorry

end OMA.S_oeis_a256007_c2
