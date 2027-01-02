-- corrects: mo-283300
import Mathlib

/-!
# 随机子偏序包含原偏序极大链的概率

https://mathoverflow.net/questions/283300

按从极小元沿覆盖边可达的点集 R 分组。只需保留 R 并排除其外边界，
其余点可以任取。布尔格中，直接用添加一个元素计算边界。
具体计算时可按基数逐层累加。初始候选层只有空集。若当前候选层为 A，
选取非空子族 B ⊆ A，乘以 p^|B| (1-p)^|A ∖ B|，下一层候选为 B 的上影。
到达全集即成功。各层因子相乘正好得到下式中 R 为各层 B 之并的那一项。
由于后续只依赖下一层候选，同一层产生相同上影的权重可直接相加。

独立性用任意指定的互不相交的保留集和排除集的联合概率表示。
-/

namespace OMA.S_mo_283300_c2
open Finset
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P]

def IndependentLaw (p : ℝ) (w : Finset P → ℝ) : Prop :=
  (∀ q, 0 ≤ w q) ∧ ∀ a b : Finset P, Disjoint a b →
    (∑ q : Finset P with a ⊆ q ∧ Disjoint b q, w q) =
      p ^ a.card * (1 - p) ^ b.card

variable [PartialOrder P]

def success (w : Finset P → ℝ) : ℝ :=
  ∑ q : Finset P with ∃ c : Set P, IsMaxChain (· ≤ ·) c ∧ c ⊆ ↑(q : Finset P), w q

def exposed (r : Finset P) : Finset P :=
  univ.filter fun x => IsMin x ∨ ∃ y ∈ r, y ⋖ x

def states (P : Type) [Fintype P] [PartialOrder P] : Finset (Finset P) :=
  univ.filter fun r => r ⊆ exposed r ∧ (IsEmpty P ∨ ∃ x ∈ r, IsMax x)

def nextSets {n : ℕ} (r : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  insert ∅ (r.biUnion fun s => (univ \ s).image fun i => insert i s)

def boolStates (n : ℕ) : Finset (Finset (Finset (Fin n))) :=
  univ.filter fun r => univ ∈ r ∧ r ⊆ nextSets r

theorem main :
    (∀ (α : Type) [Fintype α] [PartialOrder α] (p : ℝ), 0 < p → p < 1 →
      ∀ w : Finset α → ℝ, IndependentLaw p w →
        success w = ∑ r ∈ states α, p ^ r.card * (1 - p) ^ (exposed r \ r).card) ∧
    (∀ (n : ℕ) (p : ℝ), 0 < p → p < 1 →
      ∀ w : Finset (Finset (Fin n)) → ℝ, IndependentLaw p w →
        success w = ∑ r ∈ boolStates n, p ^ r.card * (1 - p) ^ (nextSets r \ r).card) := by sorry

end
end OMA.S_mo_283300_c2
