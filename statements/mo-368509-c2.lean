-- corrects: mo-368509
import Mathlib

/-!
# Barvinok counting with explicit convex constraints
https://mathoverflow.net/questions/368509

A negative answer for unrestricted convex constraints in the ordinary bit
model with exact binary output. We allow the fixed convex function x log x
on the positive half-line. The entire input is a fixed template and one
integer coefficient n written in binary. There is no separately supplied
bounding box. Even the output length has no polynomial bound in the input
length, hence neither does the running time of any bit algorithm.

This concerns general convex programs, leaving open variants restricted to
polynomial inequalities or supplied with polynomial-bit coordinate bounds.
-/

namespace OMA.S_mo_368509_c2

def region (n : ℕ) : Set (ℝ × ℝ) :=
  {p | 1 ≤ p.1 ∧ p.1 * Real.log p.1 ≤ p.2 ∧ p.2 ≤ n * p.1}

def points (n : ℕ) : Set (ℤ × ℤ) :=
  {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ region n}

/-- Even for this fixed two-variable template, no polynomial in the
binary input length bounds the number of bits required for the count.
The additive one covers zero and fixed encoding overhead up to constants. -/
theorem main :
    (∀ n : ℕ, IsClosed (region n) ∧ Convex ℝ (region n) ∧
      Bornology.IsBounded (region n) ∧ (points n).Finite ∧
      2 ^ n ≤ (points n).ncard) ∧
    ¬ ∃ C k : ℕ, ∀ n : ℕ,
      (points n).ncard.size ≤ C * (n.bits.length + 1) ^ k := by
  sorry

end OMA.S_mo_368509_c2
