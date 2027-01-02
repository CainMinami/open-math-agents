-- corrects: mo-292522
import Mathlib

namespace OMA.S_mo_292522_c2

open CategoryTheory Polynomial

/-!
# Group completion of Chow varieties
https://mathoverflow.net/questions/292522

反例取代数闭域上的仿射直线，嵌入射影直线，余维为一。
有效零循环的第 d 个 Chow 空间是 Sym^d(𝔸¹)，即首一 d 次多项式的系数空间。
循环加法是多项式乘法。允许所有次数，且在不连通的基底上可局部选取次数。
以下在仿射测试对象上写出原帖的 fppf 商所必须满足的条件。
有限仿射覆盖的选取见 Stacks Project, Tag 021L。
从 étale 图得到形式 étale 提升性质见 Tags 04G3, 04GB。
-/

variable {k : Type} [Field k]

/-- 有限仿射 fppf 覆盖。联合满射用任意基变换后的联合单射性表述。
对平坦有限表示族，覆盖时这来自忠实平坦下降，反过来可在剩余域上测试。
方块中的 E 可取基变换的张量积，允许再映入任意代数与此等价。 -/
structure Cover (A : CommAlgCat.{0} k) where
  size : ℕ
  B : Fin size → CommAlgCat.{0} k
  f : ∀ i, A ⟶ B i
  flat : ∀ i, (f i).hom.toRingHom.Flat
  fp : ∀ i, (f i).hom.toRingHom.FinitePresentation
  jointly : ∀ {D : CommAlgCat.{0} k} (g : A ⟶ D) (z : D), z ≠ 0 →
    ∃ (i : Fin size) (E : CommAlgCat.{0} k) (u : B i ⟶ E) (v : D ⟶ E),
      f i ≫ u = g ≫ v ∧ v.hom z ≠ 0

/-- 有效循环的差在商中的像。等价关系是原帖的 a+d=b+c。
在层化后这个判据仍成立，因为多项式相等可忠实平坦下降。
每个商截面局部由一对有效循环给出，仿射基底可取有限仿射覆盖。
证明只使用这些性质，连商函子的层条件都无需另加。 -/
structure ChowQuotient (F : CommAlgCat.{0} k ⥤ Type 1) where
  diff : ∀ {A : CommAlgCat.{0} k} (a b : Polynomial A), a.Monic → b.Monic → F.obj A
  natural : ∀ {A B : CommAlgCat.{0} k} (f : A ⟶ B) (a b : Polynomial A)
      (ha : a.Monic) (hb : b.Monic),
    F.map f (diff a b ha hb) =
      diff (a.map f.hom.toRingHom) (b.map f.hom.toRingHom) (ha.map _) (hb.map _)
  relation : ∀ {A : CommAlgCat.{0} k} (a b c d : Polynomial A)
      (ha : a.Monic) (hb : b.Monic) (hc : c.Monic) (hd : d.Monic),
    diff a b ha hb = diff c d hc hd ↔ a * d = b * c
  locally : ∀ {A : CommAlgCat.{0} k} (x : F.obj A),
    ∃ (U : Cover A) (a b : ∀ i, Polynomial (U.B i))
      (ha : ∀ i, (a i).Monic) (hb : ∀ i, (b i).Monic),
      ∀ i, F.map (U.f i) x = diff (a i) (b i) (ha i) (hb i)

/-- 由 Yoneda，x 给出从 Spec A 到 F 的态射。形式 étale 条件要求对
任意平方零闭浸入 Spec S → Spec R 的相容提升存在且唯一。 -/
def FormallyEtaleChart {F : CommAlgCat.{0} k ⥤ Type 1}
    {A : CommAlgCat.{0} k} (x : F.obj A) : Prop :=
  ∀ {R S : CommAlgCat.{0} k} (p : R ⟶ S), Function.Surjective p.hom →
    (∀ a b : R, p.hom a = 0 → p.hom b = 0 → a * b = 0) →
    ∀ (s : A ⟶ S) (y : F.obj R), F.map s x = F.map p y →
      ∃! t : A ⟶ R, t ≫ p = s ∧ F.map t x = y

/-- 群完备化在零循环处甚至没有带基点的形式 étale 仿射图。
若商是代数空间，取 étale 图中零点上方的一个 k 点和它的仿射开邻域
就会给出这样的图（k 代数闭）。此处对图的维数、有限型性和分支数均无限制。 -/
theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (F : CommAlgCat.{0} k ⥤ Type 1) (Q : ChowQuotient F),
    ¬ ∃ (A : CommAlgCat.{0} k) (x : F.obj A) (s : A ⟶ CommAlgCat.of k k),
      F.map s x = Q.diff 1 1 monic_one monic_one ∧ FormallyEtaleChart x := by sorry

end OMA.S_mo_292522_c2
