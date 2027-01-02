-- corrects: mo-375622
import Mathlib

/-!
# The commutator identities of the question, in the right-action convention

Source: https://mathoverflow.net/questions/375622 (question body). Groups act on each other on the
right, each group acting on itself by conjugation; from the stated compatibility condition
`g₁^(h^g) = g₁^(g⁻¹hg)`, the conjugation action is `h^g = g⁻¹ h g`. The Brown–Loday relations
`g₁g ⊗ h = (g₁^g ⊗ h^g)(g ⊗ h)` and `g ⊗ h₁h = (g ⊗ h)(g^h ⊗ h₁^h)` are said to take, for
`G = H` with conjugation, the form of the standard commutator identities
`[x₁x, y] = [x₁,y]^x [x,y]` and `[x, y₁y] = [x,y] [x,y₁]^y`.

Credit: corrected statement: @TataSatyaPratheek.

What was corrected (review issue #294713, following #259028): the question writes
`[x,y] = x y x⁻¹ y⁻¹`, and the previous edition `mo-375622` used that convention together with
the right conjugation `a^g = g⁻¹ a g`; with it both identities fail (that edition is refuted in
`S₃`). The identities are the images of the Brown–Loday relations under `g ⊗ h ↦ [g, h]` for the
right-action convention of the question, where `[x,y] = x⁻¹ y⁻¹ x y`. Here the commutator is
`[x,y] = x⁻¹ y⁻¹ x y`; the right conjugation `a^g = g⁻¹ a g`, the shape of both identities and
the binders are unchanged.

Not stated: the non-abelian tensor product of two groups, and the question's own ask about
tensor products of more than two groups.
-/

namespace OMA.S_mo_375622_c2

/-- With `[x,y] = x⁻¹ y⁻¹ x y` and `a^g = g⁻¹ a g`: `[x₁x, y] = [x₁,y]^x [x,y]` and
`[x, y₁y] = [x,y] [x,y₁]^y` in every group. -/
theorem main : ∀ (G : Type) [Group G] (x₁ x y y₁ : G),
    (x₁ * x)⁻¹ * y⁻¹ * (x₁ * x) * y = (x⁻¹ * (x₁⁻¹ * y⁻¹ * x₁ * y) * x) * (x⁻¹ * y⁻¹ * x * y) ∧
    x⁻¹ * (y₁ * y)⁻¹ * x * (y₁ * y) = (x⁻¹ * y⁻¹ * x * y) * (y⁻¹ * (x⁻¹ * y₁⁻¹ * x * y₁) * y) := by
  sorry

end OMA.S_mo_375622_c2
