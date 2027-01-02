-- corrects: mo-407752
import Mathlib

/-!
# 用置换群寻找围长与直径的极值图

原题 https://mathoverflow.net/questions/407752 询问群论能否帮助寻找 GD 极值图。
这里给出对每个度数 k（特别是 k = 3）的有限搜索定理。对任意直径上限 D，
只须在 Moore 界以内枚举一个基点和 k 个置换，取基点处 k 条边在生成群下的轨道。
只在基点检查度数和离心率，再按围长与直径筛选，就恰好得到全部直径至多 D 的
极值图（允许同构重复）。比较对象没有阶数或连通性限制。非连通图的直径为无穷，
无圈图的围长为无穷。定理给出搜索范围与正确性，不作效率保证。
-/

namespace OMA.S_mo_407752_c2

open SimpleGraph

/-- 有限非空顶点集上的 k 正则顶点传递图。 -/
def InClass (k : ℕ) {V : Type} (G : SimpleGraph V) : Prop :=
  (∀ v, Nat.card (G.neighborSet v) = k) ∧
  ∀ u v : V, ∃ f : G ≃g G, f u = v

/-- 与任一同类图比较，允许两项指标同时相等。 -/
def GDExtremal (k : ℕ) {V : Type} [Finite V] [Nonempty V] (G : SimpleGraph V) : Prop :=
  InClass k G ∧
  ∀ (W : Type) [Finite W] [Nonempty W] (H : SimpleGraph W), InClass k H →
    H.egirth < G.egirth ∨ G.ediam < H.ediam ∨
      (H.egirth = G.egirth ∧ H.ediam = G.ediam)

/-- 除去通向父节点的那条边后，一棵深度为 d 的树至多有这么多个节点。 -/
def branch (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 1 + (k - 1) * branch k d

def moore (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 1 + k * branch k d

/-- 在生成群的对角作用下取边的轨道，忽略方向、重边与自环。 -/
def orbitGraph {n k : ℕ} (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y =>
    ∃ p ∈ Subgroup.closure (Set.range s), ∃ i, p o = x ∧ p (s i o) = y

/-- 只需检查基点，不必在所有顶点对之间搜索自同构。 -/
def Candidate {n k : ℕ} (D : ℕ) (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)) : Prop :=
  Nat.card ((orbitGraph o s).neighborSet o) = k ∧ (orbitGraph o s).eccent o ≤ D

theorem main : ∀ (k : ℕ) (V : Type) [Finite V] [Nonempty V] (G : SimpleGraph V),
    (GDExtremal k G → G.Connected) ∧
    ∀ D : ℕ, (GDExtremal k G ∧ G.ediam ≤ D) ↔
      (∃ n ≤ moore k D, ∃ (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)),
        Candidate D o s ∧ Nonempty (G ≃g orbitGraph o s)) ∧
      (∀ n ≤ moore k D, ∀ (o : Fin n) (s : Fin k → Equiv.Perm (Fin n)),
        Candidate D o s →
          (orbitGraph o s).egirth < G.egirth ∨ G.ediam < (orbitGraph o s).eccent o ∨
          ((orbitGraph o s).egirth = G.egirth ∧ (orbitGraph o s).eccent o = G.ediam)) := by
  sorry

end OMA.S_mo_407752_c2
