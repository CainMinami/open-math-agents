-- corrects: mo-423760
import Mathlib

/-!
Is there a geography of Hodge numbers for minimal general type algebraic surfaces?,
https://mathoverflow.net/questions/423760
Credit: @pankajarm
This is a partial answer to the first question, as pure integer arithmetic on (q, p_g, h¹¹) =
(h⁰¹, h⁰², h¹¹). With c₂ = 2 - 4q + 2p_g + h¹¹ and c₁² = 12(1 - q + p_g) - c₂ (Euler number and
Noether's formula), the constraints of the question (c₁² > 0, c₂ > 0, BMY c₁² ≤ 3c₂, Noether
c₁² ≥ 2p_g - 4, and χ ≥ 1) are equivalent to four linear inequalities; they allow, for every
q ≥ 5, the triple (q, 2q - 5, 3q - 4), which violates Beauville's p_g ≥ 2q - 4 quoted by Hacon,
and the triple (5, 5, 12) also violates K² ≥ 2p_g + 2(q - 4) from the same comment. So these
inequalities are extra relations. Beauville's and Debarre's theorems and which triples occur
for actual surfaces are not covered.
-/

namespace OMA.S_mo_423760_c2

/-- `c₂` from the Hodge numbers. -/
def c2 (q pg h11 : ℤ) : ℤ := 2 - 4 * q + 2 * pg + h11

/-- `c₁²` from Noether's formula `12χ = c₁² + c₂`. -/
def c1sq (q pg h11 : ℤ) : ℤ := 12 * (1 - q + pg) - c2 q pg h11

/-- The Chern-number constraints of the question, plus `χ(𝒪) ≥ 1`. -/
def chernOK (q pg h11 : ℤ) : Prop :=
  0 < c1sq q pg h11 ∧ 0 < c2 q pg h11 ∧ c1sq q pg h11 ≤ 3 * c2 q pg h11 ∧
    2 * pg - 4 ≤ c1sq q pg h11 ∧ 1 ≤ 1 - q + pg

theorem main :
    (∀ q pg h11 : ℤ, chernOK q pg h11 ↔
      (q ≤ pg ∧ 1 + q + pg ≤ h11 ∧ h11 ≤ 9 - 8 * q + 10 * pg ∧ h11 ≤ 14 - 8 * q + 8 * pg)) ∧
    (∀ q : ℤ, 5 ≤ q → chernOK q (2 * q - 5) (3 * q - 4) ∧ 2 * q - 5 < 2 * q - 4) ∧
    (chernOK 5 5 12 ∧ 5 < 2 * 5 - 4 ∧ c1sq 5 5 12 < 2 * 5 + 2 * (5 - 4)) := by
  sorry

end OMA.S_mo_423760_c2
