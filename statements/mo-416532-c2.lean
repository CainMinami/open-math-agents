-- corrects: mo-416532
import Mathlib

/-!
# Exact disk count for the unit honeycomb (MathOverflow 416532)

The two triangular sublattices have generators (√3/2, 3/2) and (0, 3),
with offsets (0, 0) and (0, 1). Each vertex has unique indices
((column, offset bit), vertical period) since the first coordinate fixes
the column and the two heights differ by 1 modulo 3.
The disk is closed and its center (a,b) is arbitrary.
-/
namespace OMA.S_mo_416532_c2

noncomputable def x (n : ℤ) : ℝ := Real.sqrt 3 / 2 * n

noncomputable def y (i : ℤ × Bool) : ℝ :=
  3 / 2 * (i.1 : ℝ) + (if i.2 then 1 else 0)

noncomputable def spanY (a r : ℝ) (n : ℤ) : ℝ :=
  Real.sqrt (r ^ 2 - (x n - a) ^ 2)

theorem main : ∀ a b r : ℝ, 0 ≤ r →
    Set.ncard {p : (ℤ × Bool) × ℤ |
      (x p.1.1 - a) ^ 2 + (3 * (p.2 : ℝ) + y p.1 - b) ^ 2 ≤ r ^ 2} =
    ∑ i ∈ (Finset.Icc ⌈(a - r) / (Real.sqrt 3 / 2)⌉
        ⌊(a + r) / (Real.sqrt 3 / 2)⌋ ×ˢ (Finset.univ : Finset Bool)),
      (⌊(b - y i + spanY a r i.1) / 3⌋ -
       ⌈(b - y i - spanY a r i.1) / 3⌉ + 1).toNat := by sorry

end OMA.S_mo_416532_c2
