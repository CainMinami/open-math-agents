-- corrects: mse-1558028
import Mathlib

/-!
Math.SE 1558028. 按原题开头的协变方向取 Bf : BH → BG。
采用 numerable 主丛模型。允许在给定 f 后再选两个模型。
-/

namespace OMA.S_mse_1558028_c2

/-- 分类空间 B 及其可缩的泛主丛 E → B。右作用在每条纤维上自由且传递，
同纤维两点之间的群元素连续依赖于这两点。最后一项要求存在从属于局部截面开覆盖的
单位分解。 -/
structure Classifying (G : Type) [Group G] [TopologicalSpace G] where
  B : TopCat.{0}
  E : TopCat.{0}
  contractible : ContractibleSpace E
  p : C(E, B)
  act : E → G → E
  contAct : Continuous (fun z : E × G => act z.1 z.2)
  actOne : ∀ x, act x 1 = x
  actMul : ∀ x g h, act (act x g) h = act x (g * h)
  projAct : ∀ x g, p (act x g) = p x
  diff : E → E → G
  contDiff : ContinuousOn (fun z : E × E => diff z.1 z.2) {z | p z.1 = p z.2}
  actDiff : ∀ x y, p x = p y → act x (diff x y) = y
  diffAct : ∀ x g, diff x (act x g) = g
  numerable : ∃ (ι : Type) (U : ι → Set B) (ρ : PartitionOfUnity ι B),
    ρ.IsSubordinate U ∧ ∀ i, IsOpen (U i) ∧
      ∃ s : C(↥(U i), E), ∀ b, p (s b) = b.val

variable {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup G]

/-- 乘法方块同伦交换，不指定更高阶的相容数据。 -/
def HomotopyMultiplicative (f : C(H, G)) : Prop :=
  ContinuousMap.Homotopic
    (⟨fun z : H × H => f (z.1 * z.2), f.continuous.comp continuous_mul⟩ : C(H × H, G))
    ⟨fun z => f z.1 * f z.2,
      (f.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)⟩

/-- 用泛丛的纤维映射表达环化后得到 f。提升 F 覆盖 b，选 x 和 F x 标识
相应纤维后，F 的限制与 f 同伦。这里只要求空间之间的映射，未要求 F 等变。
由于两个全空间可缩，纤维给出基空间的环路空间模型。 -/
def Deloops (P : Classifying H) (Q : Classifying G) (f : C(H, G)) (b : C(P.B, Q.B)) :
    Prop :=
  ∃ (F : C(P.E, Q.E)) (x : P.E) (u : C(H, G)),
    (∀ y, Q.p (F y) = b (P.p y)) ∧
    (∀ h, F (P.act x h) = Q.act (F x) (u h)) ∧ u.Homotopic f

/-- 是否总能选取分类空间模型，使 f 诱导一个同伦类与选择无关的映射？ -/
theorem main :
    ∀ (H G : Type) [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
      [IsTopologicalGroup H] [IsTopologicalGroup G] (f : C(H, G)),
      HomotopyMultiplicative f →
      ∃ (P : Classifying H) (Q : Classifying G) (b : C(P.B, Q.B)),
        Deloops P Q f b ∧ ∀ b' : C(P.B, Q.B), Deloops P Q f b' → b.Homotopic b' := by sorry

end OMA.S_mse_1558028_c2
