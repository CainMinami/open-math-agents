-- corrects: oeis-a008780
import Mathlib

namespace OMA.S_oeis_a008780_c2

/-!
For OEIS A008780, take the coefficient of x^6 in MacMahon's proposed
product over k ≥ 1 of (1 - x^k)^(-multichoose d (k-1)).
A multiplicity m of part k contributes multichoose (multichoose d (k-1)) m.
The exponent for k = 1 is one, so unused weight is filled uniquely by ones.
The eleven terms below group the partitions by largest part.
-/
def macMahonSix (d : ℕ) : ℕ :=
  let e := Nat.multichoose d
  1 + (e 1 + Nat.multichoose (e 1) 2 + Nat.multichoose (e 1) 3)
    + (e 2 + e 2 * e 1 + Nat.multichoose (e 2) 2)
    + (e 3 + e 3 * e 1) + e 4 + e 5

/-- Number of d-dimensional partitions of six, using Robert Israel's
closed form from OEIS A042984 as the reference sequence. -/
def partitionsSix (d : ℕ) : ℕ :=
  (d + 1) * (d + 4) * (d^3 + 40*d^2 + 61*d + 30) / 120

theorem main : ∀ d : ℕ,
    macMahonSix d = partitionsSix d + d.choose 4 + d.choose 3 ∧
    (macMahonSix d = partitionsSix d ↔ d < 3) := by sorry

end OMA.S_oeis_a008780_c2
