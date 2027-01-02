-- corrects: mo-489326
import Mathlib

/-!
Mapping spaces in functor ∞-categories, https://mathoverflow.net/questions/489326
Credit: @pankajarm
This is a partial answer, for nerves of ordinary categories only, where Map(F, G) is the discrete set of natural
transformations and contractible means a single element. Pointwise criterion, the 1-categorical case of the end formula
Map(F, G) = ∫_c Map(F c, G c) (the reference given by skupers): (1) if every F c ⟶ G c has at most one element then so
does F ⟶ G; (2) if moreover every F c ⟶ G c is non-empty and, for every arrow c ⟶ c', the set F c ⟶ G c' has at most
one element, then F ⟶ G has exactly one element. This weakens the earlier edition's hypothesis that every value of G be
terminal. General ∞-categories are not covered.
-/

namespace OMA.S_mo_489326_c2

open CategoryTheory

theorem main :
    ∀ (C D : Type) [Category C] [Category D] (F G : C ⥤ D),
      ((∀ c : C, Subsingleton (F.obj c ⟶ G.obj c)) → Subsingleton (F ⟶ G)) ∧
      ((∀ c : C, Nonempty (F.obj c ⟶ G.obj c)) →
        (∀ (c c' : C), (c ⟶ c') → Subsingleton (F.obj c ⟶ G.obj c')) →
        Nonempty (Unique (F ⟶ G))) := by sorry

end OMA.S_mo_489326_c2
