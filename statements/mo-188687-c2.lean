-- corrects: mo-188687
import Mathlib

namespace OMA.S_mo_188687_c2

open CategoryTheory

/-! https://mathoverflow.net/questions/188687
可任选一族通过反变 Hom 检测同构的对象 T（例如全部对象）。
左侧比较处处可逆，当且仅当右伴随比较在 T 上可逆。 -/
theorem main : ∀ (A B C D : Type 1)
    [Category.{0} A] [Category.{0} B] [Category.{0} C] [Category.{0} D]
    (L : B ⥤ A) (G : A ⥤ B) (M : D ⥤ C) (F : C ⥤ D)
    (K : A ⥤ C) (R : C ⥤ A) (H : B ⥤ D) (S : D ⥤ B)
    (g : L ⊣ G) (f : M ⊣ F) (k : K ⊣ R) (h : H ⊣ S)
    (θ : G ⋙ H ≅ K ⋙ F) (T : Set C),
    (∀ (X Y : C) (u : X ⟶ Y),
      (∀ Z ∈ T, Function.Bijective (fun v : Y ⟶ Z => u ≫ v)) → IsIso u) →
    ((∀ b : B, IsIso (M.map (H.map (g.unit.app b)) ≫
      M.map (θ.hom.app (L.obj b)) ≫ f.counit.app (K.obj (L.obj b)))) ↔
    ∀ Z ∈ T, IsIso (h.unit.app (G.obj (R.obj Z)) ≫
      S.map (θ.hom.app (R.obj Z)) ≫ S.map (F.map (k.counit.app Z)))) := by sorry

end OMA.S_mo_188687_c2
