-- corrects: arxiv-2508.07383
import Mathlib

/-!
Erdős–Straus polynomial families and the role of p4, https://arxiv.org/abs/2508.07383
Credit: @pankajarm

Background result for the covering conjecture of Bilal Ghermoul (the source): the values
4p_i(x, y, z) + 1 of the first three families p1, p2, p3 (equations (4)-(6) of the source,
copied from the parent statement) with integers x, y, z ≥ 1 are never 1, and they miss 289 = 17²
(q = 72), although 289 ≡ 1 (mod 4) and 4/289 = 1/85 + 1/510 + 1/8670. So the fourth family
is needed for the conjecture. The conjecture itself (that p1, ..., p4 together cover every
integer ≡ 1 (mod 4)) is not covered: p4 is not stated here.
-/

namespace OMA.S_arxiv_2508_07383_c2

/-- The polynomial p1 of equation (4) of the source. -/
def p1 (x y z : ℤ) : ℤ := x * (4 * y * z - 1) - y * z

/-- The polynomial p2 of equation (5) of the source. -/
def p2 (x y z : ℤ) : ℤ := x * (4 * y * z - z - 1) - y * z

/-- The polynomial p3 of equation (6) of the source; it does not depend on z. -/
def p3 (x y _z : ℤ) : ℤ := x * (8 * y - 3) - 6 * y + 2

/-- The Erdős–Straus equation 4/a = 1/b + 1/c + 1/d has a solution in pairwise distinct
positive integers b, c, d. -/
def ErdosStrausSolvable (a : ℤ) : Prop :=
  ∃ b c d : ℤ, 0 < b ∧ 0 < c ∧ 0 < d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    (4 : ℚ) / a = 1 / b + 1 / c + 1 / d

theorem main :
    (∀ x y z : ℤ, 1 ≤ x → 1 ≤ y → 1 ≤ z → 1 ≤ p1 x y z ∧ 1 ≤ p2 x y z ∧ 1 ≤ p3 x y z) ∧
    (∀ x y z : ℤ, 1 ≤ x → 1 ≤ y → 1 ≤ z →
      4 * p1 x y z + 1 ≠ 289 ∧ 4 * p2 x y z + 1 ≠ 289 ∧ 4 * p3 x y z + 1 ≠ 289) ∧
    ErdosStrausSolvable 289 := by
  sorry

end OMA.S_arxiv_2508_07383_c2
