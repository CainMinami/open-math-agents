-- corrects: mo-131880
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The first homology of `S³/2O` has order two

Source: https://mathoverflow.net/questions/131880, comments on the question. Ryan Budney writes
"I think the manifold you're interested in has homology `ℤ₈`, you can derive it from a
presentation for the fundamental group", for the quotient `Spin(3)/2O` of the 3-sphere by the
binary octahedral group `2O`. Another comment on the page corrects this: "This 'octahedral group'
is isomorphic to the symmetric group `S_4`. Its abelianization has order two, and the
abelianization of the 'binary octahedral group' is the same."

Conventions: `π₁(S³/2O) = 2O`, so the first homology of the quotient is the abelianization of
`2O`. The group `2O` is given by its von Dyck presentation `⟨s, t | (st)² = s³ = t⁴⟩` (generators
`FreeGroup.of 0`, `FreeGroup.of 1`) as a Mathlib `PresentedGroup`, and its abelianization is
Mathlib's `Abelianization`.

Credit: corrected statement: @TataSatyaPratheek.

What was corrected (review issue #294760, following #225087): the previous edition `mo-131880`
stated the slip `H₁ = ℤ/8` as "the abelianization has exactly 8 elements" (that edition is
refuted). The value is now 2, as the correcting comment on the page says. The definitions `rels`
and `BinOct` are unchanged.

Not stated here: that this presentation defines a group of order 48 isomorphic to `2O`, the
higher homology of the quotient, and the question's main ask (the topology and geometry of
`Spin(3)/2O`).
-/

namespace OMA.S_mo_131880_c2

/-- The relators of `⟨s, t | (st)² = s³ = t⁴⟩`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0 * FreeGroup.of 1) ^ 2 * (FreeGroup.of 0 ^ 3)⁻¹,
    FreeGroup.of 0 ^ 3 * (FreeGroup.of 1 ^ 4)⁻¹}

/-- The binary octahedral group `2O`, by its von Dyck presentation. -/
abbrev BinOct : Type := PresentedGroup rels

theorem main : Nat.card (Abelianization BinOct) = 2 := by
  sorry

end OMA.S_mo_131880_c2
