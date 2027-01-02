-- corrects: oeis-a308823-c2
import Mathlib

/-!
# A308823: Generating function, recurrence, and quadruple sum for the sum of smallest parts of 5-part partitions

Source: https://oeis.org/A308823

OEIS A308823 (offset 0) is the sequence `a(n)` giving the sum of the smallest parts of the
partitions of `n` into 5 positive parts: `0, 0, 0, 0, 0, 1, 1, 2, 3, 5, 8, 11, 15, 21, 28, ...`.
The entry records:
1. The quadruple sum formula
   `a(n) = Sum_{l=1..floor(n/5)} Sum_{k=l..floor((n-l)/4)} Sum_{j=k..floor((n-k-l)/3)} Sum_{i=j..floor((n-j-k-l)/2)} l`.
2. Two conjectures in the Formula section:
   - Generating function:
     `x^5 / ((1 - x)^6 * (1 + x)^2 * (1 + x^2) * (1 + x + x^2) * (1 + x + x^2 + x^3 + x^4)^2)`.
   - Linear recurrence for `n > 19`:
     `a(n) = a(n-1) + a(n-2) - 2*a(n-6) - 2*a(n-7) + a(n-8) + a(n-9) + 2*a(n-10) + a(n-11)`
     `+ a(n-12) - 2*a(n-13) - 2*a(n-14) + a(n-18) + a(n-19) - a(n-20)`.

What was missing in `oeis-a308823-c2`:
The earlier edition `oeis-a308823-c2` defines `IsPart5`, `parts5`, `smallest`, and `a` and states
the quadruple sum and the linear recurrence for `n > 19`, but omits the conjectured generating
function (and the initial values `a(0)..a(19)` required to recover the generating function from
the recurrence).

This edition reuses the partition definitions `IsPart5`, `parts5`, `smallest`, and `a` from
`oeis-a308823-c2` and states all three parts in `theorem main`:
1. The formal power series identity in `PowerSeries ℤ` equivalent to the conjectured generating
   function (the denominator polynomial has constant term `1`, so it is a unit in `PowerSeries ℤ`
   and the product identity uniquely determines `a(n)` for every `n : ℕ`).
2. The linear recurrence for all `n > 19`.
3. The quadruple sum formula for all `n : ℕ`.
-/

namespace OMA.S_oeis_a308823_c3

open Finset

/-- `(x, y, z, w, v)` is a partition of `n` into 5 parts, written in increasing order:
`1 ≤ x ≤ y ≤ z ≤ w ≤ v` and `x + y + z + w + v = n`. -/
def IsPart5 (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w, v) => 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ w ≤ v ∧ x + y + z + w + v = n

instance (n : ℕ) : DecidablePred (IsPart5 n) := fun t => by
  obtain ⟨x, y, z, w, v⟩ := t
  unfold IsPart5; infer_instance

/-- The partitions of `n` into 5 parts (each part is at most `n`). -/
def parts5 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (IsPart5 n)

/-- The smallest part of a partition into 5 parts written in increasing order. -/
def smallest : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ
  | (x, _, _, _, _) => x

/-- A308823: the sum of the smallest parts of the partitions of `n` into 5 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts5 n, smallest t

open PowerSeries in
/-- The conjectured generating function and linear recurrence, together with the quadruple sum
formula, for the sum `a n` of the smallest parts of the partitions of `n` into 5 parts. -/
theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) ^ 6 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2) = X ^ 5) ∧
    (∀ n : ℕ, 19 < n →
      (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 6) - 2 * a (n - 7) + a (n - 8) + a (n - 9)
        + 2 * a (n - 10) + a (n - 11) + a (n - 12) - 2 * a (n - 13) - 2 * a (n - 14) + a (n - 18)
        + a (n - 19) - a (n - 20)) ∧
    (∀ n : ℕ, a n = ∑ l ∈ Finset.Icc 1 (n / 5), ∑ k ∈ Finset.Icc l ((n - l) / 4),
      ∑ j ∈ Finset.Icc k ((n - k - l) / 3), ∑ i ∈ Finset.Icc j ((n - j - k - l) / 2), l) := by
  sorry

end OMA.S_oeis_a308823_c3
