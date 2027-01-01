-- corrects: oeis-a298113
import Mathlib

/-!
# A298113: Solution b( ) of the complementary equation a(n) = a(1)*b(n) - a(0)*b(n-1) + 4*n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, b(2) = 5, and (b(n)) is the increasing sequence of positive integers not in (a(n)).  See Comments.

Source: https://oeis.org/A298113
Credit: @agchua

Comment of A298113 (unsigned; the entry is by Clark Kimberling, Feb 09 2018):
  Conjecture: 1/2 < a(n) - n*sqrt(2) < 3 for n >= 1.

What changed: only the constant, from sqrt(2) as printed to sqrt(5) - 1. With sqrt(2) the claim already
fails on the listed data (n = 7: b(7) = 10, but 7*sqrt(2) + 1/2 = 10.39...), and no sequence of this density
can satisfy it: the equation forces b(n)/n -> sqrt(5) - 1 = 1.236.... The constant sqrt(5) - 1 is the site's
review of the former edition, which checked the printed bounds 1/2 and 3 with it for all n < 200000. The
bounds, the range n >= 1 and the definitions are unchanged.

In the comment a(n) is the term of this entry, A298113(n), which is b(n) of the name (offset 0;
data 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, ...). The entry says that the increasing
complementary sequences a() (A298002) and b() are uniquely determined by the equation and the
initial values. IsSolution states these defining conditions: the initial values, the equation for
n >= 2 (for n = 1 it would give a(1) = 2*4 - 3 + 4 = 9, not 2), both sequences strictly increasing,
and b the increasing sequence of the positive integers not in a. The conjecture is stated for every
pair satisfying them, for n >= 1.
-/

namespace OMA.S_oeis_a298113_c2

/-- The defining conditions of the pair (a, b) = (A298002, A298113). -/
def IsSolution (a b : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧ b 1 = 4 ∧ b 2 = 5 ∧
  (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b n - a 0 * b (n - 1) + 4 * n) ∧
  StrictMono a ∧ StrictMono b ∧
  (∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a))

/-- The comment's conjecture for the terms b(n) = A298113(n), with the corrected constant:
1/2 < b(n) - n (sqrt 5 - 1) < 3 for n >= 1. -/
theorem main : ∀ a b : ℕ → ℕ, IsSolution a b → ∀ n : ℕ, 1 ≤ n →
    (1 : ℝ) / 2 < (b n : ℝ) - n * (Real.sqrt 5 - 1) ∧ (b n : ℝ) - n * (Real.sqrt 5 - 1) < 3 := by
  sorry

end OMA.S_oeis_a298113_c2
