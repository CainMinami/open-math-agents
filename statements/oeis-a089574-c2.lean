-- corrects: oeis-a089574
import Mathlib

namespace OMA.S_oeis_a089574_c2

/-! Each entry x of a word stands for the positive part x + 1.
The words of length l enumerate all ordered tuples with parts at most d + 1. -/
def words (d : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l + 1 => (Finset.range (d + 1)).biUnion fun x =>
      (words d l).image (List.cons x)

/-- A105552 on the fourth diagonal. For length l the largest part must
be d + 1 with l + d = k. Requiring d to occur makes the maximum exact.
The sum of the original parts is l + d + 3 = k + 3. -/
def diagonal (k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (k + 1),
    ((words d (k - d)).filter fun w => w.sum = d + 3 ∧ d ∈ w).card

def P (m : ℕ) : ℕ :=
  5 * m.choose 1 + 27 * m.choose 2 + 54 * m.choose 3 + 51 * m.choose 4
    + 23 * m.choose 5 + 4 * m.choose 6

/-- A089574(m + 1) = T(m + 8, m + 5) is the first difference of P. -/
theorem main : ∀ m : ℕ, diagonal (m + 5) = P (m + 1) - P m := by
  sorry

end OMA.S_oeis_a089574_c2
