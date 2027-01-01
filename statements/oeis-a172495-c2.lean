-- corrects: oeis-a172495
import Mathlib

/-!
The denominator conjecture in https://oeis.org/A172495 (offset 1).
We state the equality proposed by Franklin T. Adams-Watters. Its negation
is the original inequality conjecture. For https://oeis.org/A078257 we use
Stefano Spezia's sum formula, with A058183 counting decimal places.
-/

namespace OMA.S_oeis_a172495_c2

/-- Total width of the blocks 1 through n, including trailing zeros. -/
def places (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (Nat.digits 10 (i + 1)).length

/-- Append the decimal blocks 1 through k to the integer m. -/
def appendBlocks (m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => appendBlocks m k * 10 ^ (Nat.digits 10 (k + 1)).length + (k + 1)

/-- Move the decimal point back across the appended blocks.
The numerator in lowest terms is A172495(n). -/
def den (n : ℕ) : ℕ :=
  ((appendBlocks n n : ℚ) / 10 ^ places n).den

/-- Each summand places one block at its final decimal position. -/
def A078257 (n : ℕ) : ℕ :=
  (∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℚ) / 10 ^ places (i + 1)).den

theorem main : ∀ n : ℕ, 1 ≤ n → den n = A078257 n := by sorry

end OMA.S_oeis_a172495_c2
