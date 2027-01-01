-- corrects: mo-138237
import Mathlib

/-!
原题 https://mathoverflow.net/questions/138237 中的生成族称为 **set basis**，
有限情形下求其最小基数的问题称为 **minimum set basis problem**。
术语和群测试解释见原帖中 domotorp 的回答，以及 Damaschke、Sheikh Muhammad
和 Wiener 的 *Strict group testing and the set basis problem* 第 3 节
（https://doi.org/10.1016/j.jcta.2014.04.005）。

下文对任意超图都刻画同一族 F 何时为 set basis。此时，每个候选缺陷集
都是产生相同测试结果的所有集合中的最大元。原帖回答中候选族对取子集
封闭时，这恰好等价于非自适应严格群测试能识别候选集并拒绝所有其他输入。
-/

namespace OMA.S_mo_138237_c2

variable {V : Type}

/-- 只用并集，允许空并。基中的集合可以不属于 E。 -/
def IsSetBasis (E F : Set (Set V)) : Prop :=
  ∀ e ∈ E, ∃ G ⊆ F, ⋃₀ G = e

/-- 每条超边的补集都是一个候选缺陷集。 -/
def candidates (E : Set (Set V)) : Set (Set V) :=
  {C | Cᶜ ∈ E}

/-- 预先固定所有测试 F。缺陷集为 P 时，记录所有呈阳性的测试。 -/
def outcome (F : Set (Set V)) (P : Set V) : Set (Set V) :=
  {Q | Q ∈ F ∧ (Q ∩ P).Nonempty}

/-- 解码器只能看到阳性测试。对候选集返回其本身，对其余输入返回 none。 -/
def IsStrictDesign (D F : Set (Set V)) : Prop :=
  ∃ decode : Set (Set V) → Option (Set V), ∀ P C : Set V,
    decode (outcome F P) = some C ↔ P ∈ D ∧ P = C

/-- 满足指定条件的有限集合族能达到的基数。 -/
def sizes (p : Set (Set V) → Prop) : Set ℕ :=
  {n | ∃ F : Set (Set V), F.Finite ∧ p F ∧ F.ncard = n}

theorem main :
    ∀ {V : Type} (E : Set (Set V)),
      (∀ F, IsSetBasis E F ↔
        ∀ C ∈ candidates E, IsGreatest {P | outcome F P = outcome F C} C) ∧
      (IsLowerSet (candidates E) →
        ∀ F, IsSetBasis E F ↔ IsStrictDesign (candidates E) F) ∧
      (Finite V → ∃ k : ℕ, IsLeast (sizes (IsSetBasis E)) k ∧
        (IsLowerSet (candidates E) →
          IsLeast (sizes (IsStrictDesign (candidates E))) k)) := by sorry

end OMA.S_mo_138237_c2
