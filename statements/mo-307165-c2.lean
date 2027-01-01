-- corrects: mo-307165
import Mathlib

namespace OMA.S_mo_307165_c2

/-!
# 顶点与边均可迁的欧氏凸多胞体

对 MathOverflow 307165 作构造性回答，严格证明回答 414697 提出的充分条件。
采用 Martin Winter 博士论文 Spectral Realizations of Symmetric Graphs,
Spectral Polytopes and Edge-Transitivity
第 4.4 节的可迁标记图观点，证明猜想 4.11 中从图到有向边可迁的方向。
允许任意有限实反射群，包括分叉图、多个对称标记和可约情形。
给出全部边的轨道公式，并逐维实现 A 型单标记、对称双标记、B 型有符号坐标族和 D 型半立方体的顶点数。
此外给出超出父题两族的线性下界。这里不主张反向分类。

https://mathoverflow.net/questions/307165
https://mathoverflow.net/a/414697
-/

open scoped RealInnerProductSpace

/-- 欧氏空间中的有限点集 `V` 生成的凸多胞体。 -/
def polytope {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))

/-- 点集 `V` 的仿射包为整个空间，即多胞体满维。 -/
def IsFullDim {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  affineSpan ℝ (V : Set (EuclideanSpace ℝ (Fin d))) = ⊤

/-- 多胞体的顶点，即其极点。 -/
def vertices {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  Set.extremePoints ℝ (polytope V)

/-- 两相异顶点构成一条边，当且仅当它们之间的闭线段为暴露面。 -/
def IsEdge {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) : Prop :=
  u ≠ v ∧ u ∈ vertices V ∧ v ∈ vertices V ∧
    ∃ (ℓ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) (c : ℝ),
      (∀ x ∈ polytope V, ℓ x ≤ c) ∧
      {x ∈ polytope V | ℓ x = c} = segment ℝ u v

/-- 保持多胞体的欧氏等距变换在顶点集上可迁。 -/
def IsVertexTransitive {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ u ∈ vertices V, ∀ v ∈ vertices V,
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      g '' polytope V = polytope V ∧ g u = v

/-- 保持多胞体的欧氏等距变换在无向边集上可迁。 -/
def IsEdgeTransitive {d : ℕ} (V : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ u₁ v₁ u₂ v₂, IsEdge V u₁ v₁ → IsEdge V u₂ v₂ →
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d),
      g '' polytope V = polytope V ∧ ({g u₁, g v₁} : Set (EuclideanSpace ℝ (Fin d))) = {u₂, v₂}

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- 每个连通分支都含标记，等价地，从标记出发沿非正交关系可达所有结点。 -/
def Covers {d : ℕ} (a : Module.Basis (Fin d) ℝ (Space d)) (J : Set (Fin d)) : Prop :=
  ∀ S : Set (Fin d), J ⊆ S →
    (∀ i ∈ S, ∀ j, ⟪a i, a j⟫ ≠ 0 → j ∈ S) → ∀ i, i ∈ S

/-- 保持 Gram 矩阵和标记集的图自同构在标记结点上可迁。 -/
def TransitiveDiagram {d : ℕ} (a : Module.Basis (Fin d) ℝ (Space d)) (J : Set (Fin d)) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∃ e : Equiv.Perm (Fin d), e i = j ∧
    (∀ k, e k ∈ J ↔ k ∈ J) ∧ ∀ k l, ⟪a (e k), a (e l)⟫ = ⟪a k, a l⟫

/-- 有限正交群的基本室。各壁的单位内法向量构成基，各壁反射属于群，
闭室中同一轨道的两个点必重合。 -/
def Chamber {d : ℕ} (G : Subgroup (Space d ≃ₗᵢ[ℝ] Space d))
    (a : Module.Basis (Fin d) ℝ (Space d)) (s : Fin d → Space d ≃ₗᵢ[ℝ] Space d) : Prop :=
  (G : Set (Space d ≃ₗᵢ[ℝ] Space d)).Finite ∧
  (∀ i, ⟪a i, a i⟫ = 1 ∧ s i ∈ G ∧
    ∀ x, s i x = x - (2 * ⟪a i, x⟫) • a i) ∧
  ∀ x, (∀ i, 0 ≤ ⟪a i, x⟫) → ∀ g ∈ G, (∀ i, 0 ≤ ⟪a i, g x⟫) → g x = x

/-- 每个可迁标记图都给出满维多胞体。种子距标记壁为 1，落在其余壁上。
有向边恰为标记壁反射给出的有向点对的群轨道之并。 -/
def WythoffConstruction : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (G : Subgroup (Space d ≃ₗᵢ[ℝ] Space d))
    (a : Module.Basis (Fin d) ℝ (Space d)) (s : Fin d → Space d ≃ₗᵢ[ℝ] Space d),
    Chamber G a s → ∀ J : Set (Fin d), Covers a J → TransitiveDiagram a J →
    ∃ (p : Space d) (V : Finset (Space d)),
      (∀ i ∈ J, ⟪a i, p⟫ = 1) ∧ (∀ i ∉ J, ⟪a i, p⟫ = 0) ∧
      (V : Set _) = {x | ∃ g ∈ G, g p = x} ∧
      vertices V = (V : Set _) ∧ IsFullDim V ∧ IsVertexTransitive V ∧ IsEdgeTransitive V ∧
      (∀ x y, IsEdge V x y ↔ ∃ i ∈ J, ∃ g ∈ G, g p = x ∧ g (s i p) = y) ∧
      ∀ x y u v, IsEdge V x y → IsEdge V u v →
        ∃ g : Space d ≃ₗᵢ[ℝ] Space d, g '' polytope V = polytope V ∧ g x = u ∧ g y = v

/-- A 型对称双标记的顶点数，分别选择正、负坐标。 -/
def twinCount (n k : ℕ) : ℕ := n.choose k * (n - k).choose k

/-- 存在恰有 `N` 个顶点、顶点和边均可迁的满维欧氏凸 `d` 维多胞体。 -/
def Realized (d N : ℕ) : Prop :=
  ∃ V : Finset (Space d), IsFullDim V ∧ IsVertexTransitive V ∧
    IsEdgeTransitive V ∧ (vertices V).ncard = N

/-- 一般构造与逐维下界。四组计数按 A 型单标记、A 型双标记、B 型和半立方体排列。
不同族之间容许数值重合。最后一个逐维结论从 17 维起，逐一排除所有超单纯形和
相同正多边形的任意次笛卡尔幂，给出额外的两两组合不同的类型数下界。
双标记在 n/3（含）至 n/2（不含）之间给出严格递减的顶点数，
全部超过该维单标记超单纯形的最大顶点数，其中 n = d + 1。 -/
theorem main :
    WythoffConstruction ∧
    (∀ d : ℕ, 2 ≤ d →
      (∀ k : ℕ, 0 < k → 2 * k ≤ d + 1 → Realized d ((d + 1).choose k)) ∧
      (∀ k : ℕ, 0 < k → 2 * k < d + 1 → Realized d (twinCount (d + 1) k)) ∧
      (∀ k : ℕ, 0 < k → k ≤ d → Realized d (d.choose k * 2^k)) ∧
      (3 ≤ d → Realized d (2^(d-1))) ∧
      StrictMonoOn (Nat.choose (d + 1)) (Set.Icc 1 ((d + 1) / 2)) ∧
      StrictAntiOn (twinCount (d + 1)) {k | d + 1 ≤ 3 * k ∧ 2 * k < d + 1} ∧
      (∀ k : ℕ, d + 1 ≤ 3 * k → 2 * k < d + 1 →
        (d + 1).choose ((d + 1) / 2) < twinCount (d + 1) k)) ∧
    (∀ d : ℕ, 17 ≤ d → ∃ counts : Finset ℕ,
      counts.card = (d / 2 - d / 3) + ((2*d + 1) / 3 - 2 * Nat.log 2 (d+1)) ∧
      ∀ N ∈ counts, Realized d N ∧
        (∀ k : ℕ, N ≠ (d+1).choose k) ∧
        (∀ m r : ℕ, 2*m = d → 3 ≤ r → N ≠ r^m)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ N : ℕ,
      ∃ V : Finset (Space (2 * m)), IsFullDim V ∧ IsVertexTransitive V ∧
        IsEdgeTransitive V ∧ N ≤ (vertices V).ncard) := by
  sorry

end OMA.S_mo_307165_c2
