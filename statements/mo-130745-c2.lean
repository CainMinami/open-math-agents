-- corrects: mo-130745
import Mathlib

/-!
MO 130745 的分类空间取单纯集模型 B C = N C，同伦使用单纯柱体和区间 Δ[1]。

设分类数据来自沿 u : C ⥤ I 对纤维范畴 p : E ⥤ I 的基变换。对象 c 上的纤维是
u(c) 上的纤维，沿 f 的拉回由 u(f) 决定。第一个结论适用于所有 Grothendieck
纤维化，因而也包含群胚纤维的情形。

当 I 是群胚时，BI 是 Kan 复形，此时下方用棱柱表示的路径拉回就是
BC → BI ← BE 的同伦拉回。第二个结论对群胚上任意逆变伪函子作此计算，
允许将 Bu 换成与它同伦的 Bv。第三个结论直接处理集合值预层的元素范畴。

一般的 I 仍有方向信息。最后一个结论使用 [1] 上同一个可表预层 [1](-,0)，
说明仅保留分类映射的同伦类会丢失总空间的同伦型。
-/

namespace OMA.S_mo_130745_c2

open CategoryTheory Simplicial Opposite MonoidalCategory

/-- 双侧同伦逆，两个同伦的方向分别取自伴随的单位与余单位。 -/
def HasHomotopyInverse {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, Nonempty (SSet.Homotopy (𝟙 X) (f ≫ g)) ∧
    Nonempty (SSet.Homotopy (g ≫ f) (𝟙 Y))

section
variable {C E I : Type} [SmallCategory C] [SmallCategory E] [SmallCategory I]
  (u : C ⥤ I) (p : E ⥤ I)

/-- 严格基变换 D = C ×_I E。取逗号范畴中比较箭头由对象等式给出的满子范畴。 -/
def strict : ObjectProperty (Comma u p) :=
  fun z => ∃ h : u.obj z.left = p.obj z.right, z.hom = eqToHom h

/-- 基变换后的 Grothendieck 投影 F。 -/
def projection : (strict u p).FullSubcategory ⥤ C :=
  (strict u p).ι ⋙ Comma.fst u p

/-- BC 和 BE 的两个 n 维单形以及连接其在 BI 中的像的棱柱。
两个 [n] 图表间的自然变换等价于函子 [n] × [1] → I，
也就是指定两个端点的单纯映射 Δ[n] × Δ[1] → BI。 -/
structure Prism (n : ℕ) where
  base : ComposableArrows C n
  total : ComposableArrows E n
  path : base ⋙ u ⟶ total ⋙ p

/-- 各维棱柱构成的单纯集。单纯算子同时限制两个端点和路径。 -/
def prisms : SSet.{0} where
  obj n := Prism u p n.unop.len
  map f := ↾fun s =>
    let a := (SimplexCategory.toCat.map f.unop).toFunctor
    ⟨a ⋙ s.base, a ⋙ s.total, Functor.whiskerLeft a s.path⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def first : prisms u p ⟶ nerve C where
  app _ := ↾fun s => s.base
  naturality _ _ _ := rfl

end

/-- 单纯路径拉回的泛性质。测试对象 BK 包含所有标准单形（K = [n]），
所以这些条件将带有两个投影及泛路径的单纯集确定到同构。 -/
def ModelsPaths {X Y Z P : SSet.{0}} (u : X ⟶ Z) (p : Y ⟶ Z) (a : P ⟶ X) : Prop :=
  ∃ (b : P ⟶ Y) (H : SSet.Homotopy (a ≫ u) (b ≫ p)),
    ∀ (K : Type) [SmallCategory K] (l : nerve K ⟶ X) (r : nerve K ⟶ Y)
      (h : SSet.Homotopy (l ≫ u) (r ≫ p)),
      ∃! t : nerve K ⟶ P, t ≫ a = l ∧ t ≫ b = r ∧ (t ▷ Δ[1]) ≫ H.h = h.h

/-- 集合值预层的逆变 Grothendieck 构造及其投影。 -/
def elements {I : Type} [SmallCategory I] (φ : Iᵒᵖ ⥤ Type) :
    φ.Elementsᵒᵖ ⥤ I := (CategoryOfElements.π φ).leftOp

/-- 沿 v 拉回 [1](-,0) 得到的离散纤维化，即筛 v = 0 的满嵌入。 -/
def ClassifiedSieve {A B : Type} [SmallCategory A] [SmallCategory B]
    (j : A ⥤ B) (v : B ⥤ Fin 2) : Prop :=
  j.Full ∧ j.Faithful ∧ Function.Injective j.obj ∧
    ∀ b, (∃ a, j.obj a = b) ↔ v.obj b = 0

/-- 总空间在 BC 上的完整单纯同伦模型，以及一般离散纤维化的反例。
对任意小范畴 A，在同一个可缩底空间上，两个同伦的分类映射分别给出恒等纤维化
和总空间为 BA 的离散纤维化。若某个群胚值函子能区分 A 中的平行箭头，
则这两个总空间之间不存在下述双侧同伦等价。特别可取 A 为非平凡群的单对象群胚。 -/
theorem main :
    (∀ {C E I : Type} [SmallCategory C] [SmallCategory E] [SmallCategory I]
      (u : C ⥤ I) (p : E ⥤ I) [p.IsFibered],
      ModelsPaths (nerveMap u) (nerveMap p) (first u p) ∧
      ∃ f : nerve (strict u p).FullSubcategory ⟶ prisms u p,
        f ≫ first u p = nerveMap (projection u p) ∧ HasHomotopyInverse f) ∧
    (∀ {C G : Type} [SmallCategory C] [Groupoid.{0} G]
      (u v : C ⥤ G) (φ : Pseudofunctor (LocallyDiscrete Gᵒᵖ) Cat.{0, 0}),
      SSet.Homotopy (nerveMap u) (nerveMap v) →
      let p := Pseudofunctor.CoGrothendieck.forget φ
      ∃ f : nerve (strict u p).FullSubcategory ⟶ prisms v p,
        f ≫ first v p = nerveMap (projection u p) ∧ HasHomotopyInverse f) ∧
    (∀ {C I : Type} [SmallCategory C] [SmallCategory I] (u : C ⥤ I) (φ : Iᵒᵖ ⥤ Type),
      ModelsPaths (nerveMap u) (nerveMap (elements φ)) (first u (elements φ)) ∧
      ∃ f : nerve (u.op ⋙ φ).Elementsᵒᵖ ⟶ prisms u (elements φ),
        f ≫ first u (elements φ) = nerveMap (elements (u.op ⋙ φ)) ∧ HasHomotopyInverse f) ∧
    (∀ (A : Type) [SmallCategory A],
      ∃ (B : Type) (_ : SmallCategory B) (j : A ⥤ B) (b : B) (v w : B ⥤ Fin 2),
        ClassifiedSieve (𝟭 B) v ∧ ClassifiedSieve j w ∧
        Nonempty (SSet.Homotopy (nerveMap v) (nerveMap w)) ∧
        Nonempty (SSet.Homotopy (𝟙 (nerve B)) (nerveMap ((Functor.const B).obj b))) ∧
        (∃ z : B, w.obj z = 1) ∧
        (∀ (G : Type) [Groupoid.{0} G] (q : A ⥤ G) {x y : A} (f g : x ⟶ y),
          q.map f ≠ q.map g → ¬ ∃ e : nerve A ⟶ nerve B, HasHomotopyInverse e)) := by sorry

end OMA.S_mo_130745_c2
