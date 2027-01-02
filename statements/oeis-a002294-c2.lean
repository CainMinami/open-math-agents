-- corrects: oeis-a002294
import Mathlib

/-!
# OEIS A002294 — four copies of each letter, avoiding 231 and 221

Source: https://oeis.org/A002294
See Defant and Kravitz, *Stack-sorting for words*, Theorem 5.6
(https://arxiv.org/abs/1809.09158), specialized to multiplicity four.
The alphabet is numbered from 0 to n - 1. The parent used the formula
for multiplicity three. For four copies the numerator is binomial(5n,n)
and the denominator is 4n + 1.
-/

namespace OMA.S_oeis_a002294_c2

/-- Every letter lies in the alphabet, and each alphabet letter occurs four times. -/
def Uniform (n : ℕ) (w : List ℕ) : Prop :=
  (∀ x ∈ w, x < n) ∧ ∀ x < n, w.count x = 4

/-- A forbidden subsequence has third letter smaller than the first.
The first is smaller than the second for 231, or equal to it for 221.
List.Sublist allows gaps between the three positions. -/
def Avoid (w : List ℕ) : Prop :=
  ∀ a b c : ℕ, c < a → a ≤ b → ¬ List.Sublist [a, b, c] w

/-- Number of distinct words, including the empty word when n = 0. -/
noncomputable def count (n : ℕ) : ℕ :=
  Set.ncard {w : List ℕ | Uniform n w ∧ Avoid w}

theorem main :
    ∀ n : ℕ, count n * (4 * n + 1) = (5 * n).choose n := by
  sorry

end OMA.S_oeis_a002294_c2
