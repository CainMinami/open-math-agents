-- corrects: mo-280569
import Mathlib

/-!
MathOverflow 280569, Quotifiable Subcategories.
https://mathoverflow.net/questions/280569

Popescu's dense subcategories are Serre classes. The quotient is the additive
localization at maps with kernel and cokernel in P. We allow large Hom types
in C. For P = ker H the quotient inherits local smallness from the target,
and every induced functor is faithful. For smaller P we give the exact criterion.
-/
namespace OMA.S_mo_280569_c2
open CategoryTheory CategoryTheory.Limits

theorem main : ∀ {C : Type 2} [Category.{1} C] [Abelian C]
    {D : Type 2} [Category.{1} D] [Abelian D]
    (H : C ⥤ D) [PreservesFiniteLimits H] [PreservesFiniteColimits H],
    H.kernel.IsSerreClass ∧
    ∀ (P : ObjectProperty C) [P.IsSerreClass],
      Nonempty (Abelian P.isoModSerre.Localization) ∧
      PreservesFiniteLimits P.isoModSerre.Q ∧
      PreservesFiniteColimits P.isoModSerre.Q ∧
      ((∃ G : P.isoModSerre.Localization ⥤ D, Nonempty (P.isoModSerre.Q ⋙ G ≅ H)) ↔
        P ≤ H.kernel) ∧
      (∀ G : P.isoModSerre.Localization ⥤ D, (P.isoModSerre.Q ⋙ G ≅ H) →
        (G.Faithful ↔ P = H.kernel)) ∧
      (P = H.kernel → LocallySmall.{0} D → LocallySmall.{0} P.isoModSerre.Localization) := by
  sorry

end OMA.S_mo_280569_c2
