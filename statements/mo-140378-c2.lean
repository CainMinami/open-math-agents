-- corrects: mo-140378
import Mathlib

/-!
Nithilher, MathOverflow 140378, and the answer by მამუკა ჯიბლაძე
(https://mathoverflow.net/questions/140378, CC BY-SA 3.0).

We state the answer's Euler-product recurrence at degree m. B k enumerates
partitions with parts at most k. By conjugation and removal of a column,
X^k B k enumerates partitions into exactly k positive parts. Thus F m
counts pairs with equal numbers of parts through degree m. All cutoffs
are exact in these degrees. The first term on the right uses only earlier
zero-charge counts since 1 - E m has zero constant coefficient. The second
is the alternating triangular-number sum of ordinary partition numbers.
-/

namespace OMA.S_mo_140378_c2
open PowerSeries Finset
noncomputable section
abbrev PS := PowerSeries ℤ

def E (k : ℕ) : PS := ∏ j ∈ range k, (1 - X ^ (j+1) : PS)
def B (k : ℕ) : PS := invOfUnit (E k) 1
def F (m : ℕ) : PS := ∑ k ∈ range (m+1), (X ^ k * B k)^2
def theta (m : ℕ) : PS :=
  1 + 2 * ∑ j ∈ range m, (-1 : PS)^(j+1) * X ^ ((j+1)*(j+2)/2)

theorem main : ∀ m : ℕ, coeff m (F m) =
    coeff m ((1 - E m) * F m) + coeff m (theta m * B m) := by sorry

end
end OMA.S_mo_140378_c2
