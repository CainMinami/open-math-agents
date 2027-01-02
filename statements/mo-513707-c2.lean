-- corrects: mo-513707
import Mathlib

/-!
Checking one group for torsion, https://mathoverflow.net/questions/513707
Credit: @pankajarm
`G` is the group of the source, `⟨a, b, c, d ∣ r₁, ..., r₇⟩`, and `t = w₄⁻¹ w₁ = (d b a b)⁻¹ (d² c a)` is the element
built from the first and the fourth term of the claimed zero divisor.
`main` proves: `t³ = 1` already follows from `r₁, ..., r₇`; `t` normally generates `G`; if `G` is nontrivial then `t`
has order exactly 3; hence `G` is torsion-free if and only if `G` is the trivial group.
So `G` is no counterexample to the zero-divisor conjecture. The idea to look at `t` is from Henrik Rüping's answer.
This is a partial answer: whether `G` is trivial is not decided here.
-/

namespace OMA.S_mo_513707_c2

abbrev F := FreeGroup (Fin 4)
abbrev a : F := FreeGroup.of 0
abbrev b : F := FreeGroup.of 1
abbrev c : F := FreeGroup.of 2
abbrev d : F := FreeGroup.of 3

/-- The seven relators of the source. -/
def relators : Set F :=
  {d * c * b * c⁻¹ * d⁻¹ * b * a * b⁻¹ * a⁻¹ ^ 2,
   c * d * c⁻¹ * d⁻¹ * a⁻¹ * b⁻¹ * a * c * d * b⁻¹ ^ 2,
   b * a * b * d * b ^ 2 * d⁻¹ * c⁻¹ * a⁻¹ ^ 2 * c⁻¹ * d⁻¹,
   d * c * d * b⁻¹ * d⁻¹ * a⁻¹ * c⁻¹ * d * b ^ 2 * d⁻¹ * c⁻¹ * a⁻¹,
   d * c * d * a * c * d * b⁻¹ ^ 2 * d⁻¹ * a⁻¹ * b⁻¹ * d⁻¹ * c⁻¹,
   d * c * a * b * d⁻¹ * b⁻¹ ^ 2 * d⁻¹ * a * c * d * b⁻¹ ^ 2,
   b * a * d * c * b⁻¹ * d⁻¹ * a⁻¹ * c⁻¹ * a * c * d * b⁻¹ ^ 2 * d⁻¹}

/-- The group of the source. -/
abbrev G := PresentedGroup relators

/-- The element `w₄⁻¹ w₁` of `G`, where `w₁ = d² c a` and `w₄ = d b a b`. -/
def t : G := PresentedGroup.mk relators ((d * b * a * b)⁻¹ * (d ^ 2 * c * a))

theorem main :
    t ^ 3 = 1 ∧ Subgroup.normalClosure {t} = ⊤ ∧ (Nontrivial G → orderOf t = 3) ∧
      ((∀ g : G, IsOfFinOrder g → g = 1) ↔ Subsingleton G) := by sorry

end OMA.S_mo_513707_c2
