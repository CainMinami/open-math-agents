-- corrects: oeis-a103995
import Mathlib

/-!
https://oeis.org/A103995 (Ralf Stephan), https://oeis.org/A103910 and
https://oeis.org/A010048. We include existence and uniqueness of the two-sided
inverse in the conclusion. The triangle starts at row zero and its first
column as a sequence starts at index one.
-/
namespace OMA.S_oeis_a103995_c2

def fibFact (n : ℕ) : ℚ := ∏ j ∈ Finset.Icc 1 n, (Nat.fib j : ℚ)

def fibonomial (n k : ℕ) : ℚ :=
  if k ≤ n then fibFact n / (fibFact k * fibFact (n - k)) else 0

def IsInverse (T : ℕ → ℕ → ℚ) : Prop :=
  (∀ n m, n < m → T n m = 0) ∧
  (∀ n m, ∑ k ∈ Finset.range (n + 1), fibonomial n k * T k m =
    if n = m then 1 else 0) ∧
  (∀ n m, ∑ k ∈ Finset.range (n + 1), T n k * fibonomial k m =
    if n = m then 1 else 0)

def a (T : ℕ → ℕ → ℚ) (n : ℕ) : ℚ := T (n - 1) 0

theorem main : (∃! T, IsInverse T) ∧
    ∀ T, IsInverse T → a T 1 = 1 ∧
      ∀ n : ℕ, 2 ≤ n →
        a T n = -∑ i ∈ Finset.Icc 1 (n - 1), a T i * fibonomial (n - 1) (i - 1) := by
  sorry

end OMA.S_oeis_a103995_c2
