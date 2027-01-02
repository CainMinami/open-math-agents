-- corrects: mo-357594
import Mathlib

namespace OMA.S_mo_357594_c2

open Finset
open scoped Classical

/-!
# 以最小代价破坏网络（MathOverflow 357594）

原题 https://mathoverflow.net/questions/357594 允许从符合常数项统计量的参数族中
随机抽图。这里在每个有限样本空间上取均匀分布，给出两个概率为一的反例和一个通用下界。
每个样本空间都至少有 2^n 个不同的带标号图。n 是层数，图的顶点总数记为 N。

* 只指定度数分布与度间边数。固定 k ≥ 4，有 3n 个度为 3k 的点，其余 3kn 个点
  度为 3，同度端点之间的边数为零。对所有符合这些统计量的连通简单图，按度数
  禁用高度点恰好花费 N/(k+1)，只剩孤立点。因此即使 k 固定为 4 也达不到
  (1/4 - o(1))N，且不存在独立于度数上界的正比例下界。另给出预先指定度数类
  标签的版本，禁用集可以在抽图之前选好。
* 为考察原题允许的一般参数族，在三正则情形还指定一项与位置有关的统计量。
  把 r³ 层排成环，跨越环距离大于 r 的边数为零。存在与抽样结果无关的禁用集，
  代价和剩余最大分量均至多 N/r。这里 N = 6r³。该结论仅针对这个空间模型，
  不断言仅按度数抽样的均匀三正则图也有此性质。
* 对任意连通图，若剩余分量至多有 m 个点且 m < N，最大度至多为 D，
  则代价至少为 N/(1 + Dm)。固定 D 且 m = o(N) 时此下界趋于无穷。
-/

abbrev Layer (k : ℕ) := Fin 3 ⊕ (Fin 3 × Fin k)
abbrev V (n k : ℕ) := Fin n × Layer k

noncomputable def sample {X : Type} [Fintype X] (P : SimpleGraph X → Prop) :
    Finset (SimpleGraph X) := univ.filter P

noncomputable def probability {X : Type} [Fintype X] (P E : SimpleGraph X → Prop) : ℚ :=
  ((sample P).filter E).card / ((sample P).card : ℚ)

/-- 在未禁用顶点之间取可达关系。只从未禁用的起点计算分量。 -/
def Survives {X : Type} (G : SimpleGraph X) (S : Finset X) (x y : X) : Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ S ∧ b ∉ S) x y

def Fragments {X : Type} [Fintype X] (G : SimpleGraph X) (S : Finset X) (m : ℕ) : Prop :=
  ∀ x ∉ S, (univ.filter (Survives G S x)).card ≤ m

noncomputable def hubs {n k : ℕ} (G : SimpleGraph (V n k)) : Finset (V n k) :=
  univ.filter fun x => G.degree x = 3 * k

/-- 不预先固定度数类的标签。对 k ≥ 4，最后一项等价于两个同度类的内部边数都为零。 -/
def Joint {n k : ℕ} (G : SimpleGraph (V n k)) : Prop :=
  G.Connected ∧ (hubs G).card = 3 * n ∧ (∀ x ∉ hubs G, G.degree x = 3) ∧
    ∀ x y, G.Adj x y → (x ∈ hubs G ↔ y ∉ hubs G)

/-- 高度点的标签由模型事先指定。 -/
def high (n k : ℕ) : Finset (V n k) :=
  univ.image (fun p : Fin n × Fin 3 => (p.1, Sum.inl p.2))

def Prescribed {n k : ℕ} (G : SimpleGraph (V n k)) : Prop :=
  Joint G ∧ hubs G = high n k

/-- 位置是公开标签。最后两项允许边跨过环的首尾分界。 -/
def LocalCubic (r : ℕ) {n : ℕ} (G : SimpleGraph (V n 1)) : Prop :=
  G.Connected ∧ (∀ x, G.degree x = 3) ∧ ∀ x y, G.Adj x y →
    (x.1.val ≤ y.1.val + r ∧ y.1.val ≤ x.1.val + r) ∨
    n + y.1.val ≤ x.1.val + r ∨ n + x.1.val ≤ y.1.val + r

theorem main :
    (∀ k ≥ 4, ∀ n ≥ 3,
      2 ^ n ≤ (sample (@Joint n k)).card ∧
      probability (@Joint n k) (fun G =>
        (k + 1) * (hubs G).card = Fintype.card (V n k) ∧ Fragments G (hubs G) 1) = 1 ∧
      2 ^ n ≤ (sample (@Prescribed n k)).card ∧
      (k + 1) * (high n k).card = Fintype.card (V n k) ∧
      probability (@Prescribed n k) (fun G => Fragments G (high n k) 1) = 1) ∧
    (∀ r ≥ 3, let n := r * (r * r)
      2 ^ n ≤ (sample (@LocalCubic r n)).card ∧
      ∃ S : Finset (V n 1), r * S.card ≤ Fintype.card (V n 1) ∧
        probability (@LocalCubic r n) (fun G => Fragments G S (6 * (r * r))) = 1) ∧
    (∀ (X : Type) [Fintype X] (G : SimpleGraph X) (D m : ℕ) (S : Finset X),
      G.Connected → (∀ x, G.degree x ≤ D) → Fragments G S m →
      Fintype.card X ≤ max m (S.card * (1 + D * m))) := by sorry

end OMA.S_mo_357594_c2
