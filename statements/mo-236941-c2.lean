-- corrects: mo-236941
import Mathlib

/-!
来源 https://mathoverflow.net/questions/236941
原帖评论指出有限交集条件有误。这里给出一般的局部判据及有限正规子群产生的例子。
-/
namespace OMA.S_mo_236941_c2

variable {G : Type} [Group G]

/-- 商空间中距离至多 r，即左乘一个长度至多 r 的词可以到达。 -/
def Reach (S : Finset G) (H : Subgroup G) (r : ℕ) (a b : G ⧸ H) : Prop :=
  ∃ w : List G, w.length ≤ r ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod • a = b

/-- 存在粗满射，两个方向的距离均满足仿射界。 -/
def QI (S : Finset G) (H K : Subgroup G) : Prop :=
  ∃ (f : G ⧸ H → G ⧸ K) (A B : ℕ), 1 ≤ A ∧
    (∀ y, ∃ x, Reach S K B (f x) y) ∧
    (∀ r x x', Reach S H r x x' → Reach S K (A*r+B) (f x) (f x')) ∧
    (∀ r x x', Reach S K r (f x) (f x') → Reach S H (A*r+B) x x')

/-- 对应关系将每条边（含自环）的任意一对对应端点用 T 中的某个元素连接。 -/
def LocalControl (S : Finset G) (H K : Subgroup G)
    (R : G ⧸ H → G ⧸ K → Prop) (T : Finset G) : Prop :=
  ∀ x x' y y', R x y → R x' y' → (x = x' ∨ ∃ s ∈ S, s • x = x') →
    ∃ t ∈ T, t • y = y'

/-- 任意两张 Schreier 图拟等距当且仅当存在覆盖两侧的关系，使双向的边
仅需有限种群平移即可连接。例子包括平凡子群与任意非平凡有限正规子群，
它们不可能被群自同构互相映到。 -/
theorem main : ∀ (G : Type) [Group G] (S : Finset G)
    (H K : Subgroup G), (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    (QI S H K ↔ ∃ (R : G ⧸ H → G ⧸ K → Prop) (T : Finset G),
      (∀ x, ∃ y, R x y) ∧ (∀ y, ∃ x, R x y) ∧
      LocalControl S H K R T ∧ LocalControl S K H (fun y x => R x y) T) ∧
    (∀ N : Subgroup G, N.Normal → Finite N → H ≤ N → K ≤ N → QI S H K) := by sorry

end OMA.S_mo_236941_c2
