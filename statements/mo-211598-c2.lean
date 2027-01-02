-- corrects: mo-211598
import Mathlib

/-!
# 243 阶、幂零类为 3 的群的目录名称

原题 https://mathoverflow.net/questions/211598 询问这个群是否已有名称。
采用原帖中 Marty Isaacs 给出的 SmallGroups 标识 [243,9] 作为答案。
这里验证该目录标识所指的同构类型，不对文献中是否另有俗名称谓作断言。

下方的表示取自 https://www.lmfdb.org/Groups/Abstract/243.9 的 Presentation。
按顺序用 0, 1, 2, 3 表示 a, b, c, d。将共轭关系 x^y = w 写成 x y = y w。
Mathlib 的 lowerCentralSeries 从 0 开始，故第 1、2 项分别是原题的 G₂、G₃。
-/

namespace OMA.S_mo_211598_c2

def SatisfiesCondition (G : Type) [Group G] : Prop :=
  Nat.card G = 243 ∧
  Group.nilpotencyClass G = 3 ∧
  (Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1).index = 9 ∧
  Nat.card (Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2) = 9 ∧
  ∃ f : (G ⧸ Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1) →
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2,
    Function.Bijective f ∧ ∀ g : G, (f (QuotientGroup.mk g) : G) = g ^ 3

def relators243_9 : Set (FreeGroup (Fin 4)) :=
  let a := FreeGroup.of (0 : Fin 4)
  let b := FreeGroup.of (1 : Fin 4)
  let c := FreeGroup.of (2 : Fin 4)
  let d := FreeGroup.of (3 : Fin 4)
  { b ^ 3, c ^ 3, d ^ 9,
    a * c * (c * a)⁻¹, b * c * (c * b)⁻¹, c * d * (d * c)⁻¹,
    a ^ 3 * (c ^ 2 * d ^ 3)⁻¹,
    b * a * (a * (b * c))⁻¹,
    d * a * (a * (b ^ 2 * c ^ 2 * d ^ 4))⁻¹,
    d * b * (b * (c ^ 2 * d ^ 7))⁻¹ }

abbrev SmallGroup243_9 := PresentedGroup relators243_9

theorem main :
    ∀ (G : Type) [Group G], SatisfiesCondition G ↔ Nonempty (G ≃* SmallGroup243_9) := by
  sorry

end OMA.S_mo_211598_c2
