-- corrects: mo-338522
import Mathlib

/-!
# 张量与 Hom 伴随的代数和余代数
https://mathoverflow.net/questions/338522

对任意交换环 R 和模 A，以下给出两个只需在给定模 X 上选取子模的分类。
记 T X = Hom(A, A ⊗ X)，C X = A ⊗ Hom(A, X)。η 把 x 送到 a ↦ a ⊗ x，
ε 是求值。μ 是在 Hom 内求值，δ 是在张量的第二因子上应用 η。

* 选 K ≤ T X，商映射 q 使 qη 为同构，且 μ 把 ker(T q) 送进 K。
* 选 D ≤ C X，包含映射 i 使 εi 为同构，且 δ 把 D 送进 im(C i)。

态射分别是使 T f 或 C f 保持所选子模的线性映射。两条判据都只涉及已知的
线性映射，无需给出作用或余作用。取 R = F[t] 时，A 可以是带任意线性算子
的 F 向量空间，Hom 取与算子相容的映射，张量积按算子的作用平衡。
-/

namespace OMA.S_mo_338522_c2

open CategoryTheory MonoidalCategory MonoidalClosed

variable {R : Type} [CommRing R]

/-- 带有满足指定条件的子模的模。 -/
structure Marked (F : ModuleCat.{0} R ⥤ ModuleCat.{0} R)
    (P : ∀ X, Submodule R (F.obj X) → Prop) where
  X : ModuleCat.{0} R
  S : Submodule R (F.obj X)
  valid : P X S

instance markedCategory (F : ModuleCat.{0} R ⥤ ModuleCat.{0} R)
    (P : ∀ X, Submodule R (F.obj X) → Prop) : Category (Marked F P) where
  Hom M N := { f : M.X ⟶ N.X // ∀ x ∈ M.S, F.map f x ∈ N.S }
  id M := ⟨𝟙 M.X, by intro x hx; rw [F.map_id, ModuleCat.id_apply]; exact hx⟩
  comp f g := ⟨f.val ≫ g.val, by
    intro x hx
    rw [F.map_comp, ModuleCat.comp_apply]
    exact g.property _ (f.property _ hx)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

/-- 用商映射及其核检验 K。 -/
def QuotientTest (T : CategoryTheory.Monad (ModuleCat.{0} R)) (X : ModuleCat.{0} R)
    (K : Submodule R (T.obj X)) : Prop :=
  let q := ModuleCat.ofHom K.mkQ
  IsIso (T.η.app X ≫ q) ∧
    LinearMap.ker (T.map q).hom ≤ K.comap (T.μ.app X).hom

/-- 用包含映射及其像检验 D。 -/
def ImageTest (G : Comonad (ModuleCat.{0} R)) (X : ModuleCat.{0} R)
    (D : Submodule R (G.obj X)) : Prop :=
  let i := ModuleCat.ofHom D.subtype
  IsIso (i ≫ G.ε.app X) ∧
    D ≤ (LinearMap.range (G.map i).hom).comap (G.δ.app X).hom

theorem main : ∀ (R : Type) [CommRing R] (A : ModuleCat.{0} R),
    let T := (ihom.adjunction A).toMonad
    let G := (ihom.adjunction A).toComonad
    Nonempty (T.Algebra ≌ Marked T.toFunctor (QuotientTest T)) ∧
    Nonempty (G.Coalgebra ≌ Marked G.toFunctor (ImageTest G)) := by sorry

end OMA.S_mo_338522_c2
