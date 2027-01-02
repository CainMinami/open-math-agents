-- corrects: mo-235798
import Mathlib

/-!
MathOverflow 235798, https://mathoverflow.net/questions/235798
这里形式化原帖最后提出的具体问题，即第一 Fraenkel 模型中原子集的乘法消去律。

采用该置换模型的外部有限支撑表述。给 X 和 Y 取共同的有限支撑，将其中的
原子编号为 Fin k，把剩余原子编号为 ℕ。这是模型外的编号，模型内不假定
原子集可数。逐点固定共同支撑的群就是剩余原子的全置换群。它作用于 X 和 Y，
每个元素都有有限支撑。反过来，这类作用可用模型中的集合表示。每个轨道都可用
一个有限互异原子元组的轨道按坐标置换子群取商来编码（取代表元的最小支撑），
再用纯集合标记各轨道。尤其是有序互异元组及其带纯标记的不交并可直接使用。

模型中的双射恰好是函数图有有限支撑的双射，允许在共同支撑外再固定任意有限
多个原子。乘积上的作用保留全部原子，包括共同支撑中的 k 个原子。
这里不主张解决原帖另问的关于任意无限基数的 ZF 一般问题。
-/

namespace OMA.S_mo_235798_c2

abbrev G := Equiv.Perm ℕ

def Fixes (s : Finset ℕ) (g : G) : Prop := ∀ i ∈ s, g i = i

structure FM (X : Type) where
  act : G → X → X
  one_act : ∀ x, act 1 x = x
  mul_act : ∀ g h x, act (g * h) x = act g (act h x)
  supported : ∀ x, ∃ s : Finset ℕ, ∀ g, Fixes s g → act g x = x

def Equipotent {X Y : Type} (a : G → X → X) (b : G → Y → Y) : Prop :=
  ∃ (e : X ≃ Y) (s : Finset ℕ), ∀ g, Fixes s g → ∀ x, e (a g x) = b g (e x)

def timesAtoms {X : Type} (a : FM X) (k : ℕ) (g : G) :
    X × (Fin k ⊕ ℕ) → X × (Fin k ⊕ ℕ) :=
  Prod.map (a.act g) (Sum.map id g)

theorem main : ∀ (k : ℕ) (X Y : Type) (a : FM X) (b : FM Y),
    Equipotent (timesAtoms a k) (timesAtoms b k) → Equipotent a.act b.act := by sorry

end OMA.S_mo_235798_c2
