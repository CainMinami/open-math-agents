-- corrects: mo-418434
import Mathlib

/-!
MathOverflow 418434, https://mathoverflow.net/questions/418434
Ahman et al., Fibrations of algebras (arXiv:2408.16581).
The total category has fibre the algebras of F(c,-). For F(c,x) = G(c)
we recover the comma projection, in particular the domain projection
of the arrow category for G = Id, with coslices as fibres.
-/
namespace OMA.S_mo_418434_c2
open CategoryTheory
open scoped CategoryTheory.Prod

variable {C X : Type} [Category.{0} C] [Category.{0} X]

structure Total (F : C × X ⥤ X) where
  c : C
  x : X
  act : F.obj (c, x) ⟶ x

variable {F : C × X ⥤ X}

structure AlgSquare (a b : Total F) where
  u : a.c ⟶ b.c
  v : a.x ⟶ b.x
  comm : F.map (u ×ₘ v) ≫ b.act = a.act ≫ v

instance : Category (Total F) where
  Hom := AlgSquare
  id a := ⟨𝟙 _, 𝟙 _, by change F.map (𝟙 (a.c, a.x)) ≫ _ = _; simp⟩
  comp {a b d} f g := ⟨f.u ≫ g.u, f.v ≫ g.v, by
    change F.map ((f.u ×ₘ f.v) ≫ (g.u ×ₘ g.v)) ≫ _ = _
    rw [F.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp

def projection (F : C × X ⥤ X) : Total F ⥤ C where
  obj a := a.c
  map f := f.u

theorem main : ∀ (A B : Type) [Category.{0} A] [Category.{0} B],
    (∀ F : A × B ⥤ B, (projection F).IsFibered) ∧
    (∀ G : A ⥤ B, ∃ e : Total (CategoryTheory.Prod.fst A B ⋙ G) ≌ Comma G (𝟭 B),
      e.functor ⋙ Comma.fst G (𝟭 B) = projection (CategoryTheory.Prod.fst A B ⋙ G)) := by
  sorry

end OMA.S_mo_418434_c2
