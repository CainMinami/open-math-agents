-- corrects: mo-243022
import Mathlib

/-!
# 具有相容、一致及余相容自作用的半群

原题由 James Smith 提出，见 https://mathoverflow.net/questions/243022 。
原题询问这类结构已有的研究及其数学性质。文献依据为 Wolfgang Rump,
*L-algebras, self-similarity, and l-groups*, J. Algebra 320 (2008), 2328–2348,
https://doi.org/10.1016/j.jalgebra.2008.05.033 。其中 (A)、(H)、(S) 依次是原题的
三条等式，(L) 是 cycloid 恒等式。参见定义 3、命题 5 及其推论 1，以及第 3 节
的自由幺半群构造（定理 2、命题 7 和式 (21)）。

下述定理将文献联系表述为可验证的数学结论。一般半群的作用给出 cycloid，
一致性等式的公共值定义了交换结合运算，各作用映射保持该运算。反之，
每个 cycloid 都可实现为这类幺半群中对作用封闭的子集。最后精确刻画文献中的
self-similar left hoop 子类，只有这一部分要求额外的对角等式 (E)。
-/

namespace OMA.S_mo_243022_c2

/-- 原题的三条等式，乘法按原题的顺序书写。 -/
def Laws {G : Type} [Semigroup G] (act : G → G → G) : Prop :=
  (∀ h g f, act (h * g) f = act h (act g f)) ∧
  (∀ f g, act f g * f = act g f * g) ∧
  (∀ f h g, act f (h * g) = act (act g f) h * act f g)

/-- Rump 的 cycloid，无需左平移可逆。 -/
def Cycloid {X : Type} (op : X → X → X) : Prop :=
  ∀ x y z, op (op x y) (op x z) = op (op y x) (op y z)

/-- Rump 定义 3 的 left hoop，以及定义 2 的自相似性。
主下集由 y ≤ x 当且仅当 act y x = 1 给出。 -/
def SelfSimilarLeftHoop {M : Type} [Monoid M] (act : M → M → M) : Prop :=
  (∀ a, act a a = 1) ∧
  (∀ a b c, act (a * b) c = act a (act b c)) ∧
  (∀ a b, act a b * a = act b a * b) ∧
  ∀ x, Function.Bijective (fun y : {y : M // act y x = 1} => act x y.val)

theorem main :
    (∀ (G : Type) [Semigroup G] (act : G → G → G), Laws act →
      let m := fun x y => act x y * x
      Cycloid act ∧ (∀ x y, m x y = m y x) ∧
        (∀ x y z, m (m x y) z = m x (m y z)) ∧
        (∀ x y z, act x (m y z) = m (act x y) (act x z))) ∧
    (∀ (X : Type) (op : X → X → X), Cycloid op ↔
      ∃ (M : Type) (_inst : Monoid M) (act : M → M → M) (i : X → M),
        Laws act ∧ (∀ a, act 1 a = a) ∧ (∀ a, act a 1 = 1) ∧
        Function.Injective i ∧ ∀ x y, i (op x y) = act (i x) (i y)) ∧
    (∀ (M : Type) [Monoid M] (act : M → M → M),
      (Laws act ∧ (∀ x, act x x = 1)) ↔ SelfSimilarLeftHoop act) := by
  sorry

end OMA.S_mo_243022_c2
