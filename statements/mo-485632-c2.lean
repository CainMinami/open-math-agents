-- corrects: mo-485632
import Mathlib

/-!
About the ramification of field extension to obtain semi-stable elliptic curve, https://mathoverflow.net/questions/485632
Credit: @pankajarm
Background result for the question's p = 3 family `E : Y² + 3cXY + aY = X³`, `a + b = c³`, `a, b` coprime and
nonzero: the 3-adic valuation of `j(E) = c₄³/Δ` is negative (potentially multiplicative reduction at 3) iff
`3⁴ ∣ a` or `3⁴ ∣ b`; otherwise `j` is 3-integral (potentially good reduction at 3). This splits the family
into the two cases that the standard theory treats separately. The construction of a field `F` of bounded
discriminant (the user523984 comments' argument) and the reduction types over `F` are not covered.
-/

namespace OMA.S_mo_485632_c2

/-- E : Y^2 + 3cXY + aY = X^3. -/
def E (a c : ℤ) : WeierstrassCurve ℤ := ⟨3 * c, 0, a, 0, 0⟩

theorem main :
    ∀ a b c : ℤ, a + b = c ^ 3 → IsCoprime a b → a ≠ 0 → b ≠ 0 →
      (padicValRat 3 (((E a c).c₄ : ℚ) ^ 3 / ((E a c).Δ : ℚ)) < 0 ↔ (81 ∣ a ∨ 81 ∣ b)) := by
  sorry

end OMA.S_mo_485632_c2
