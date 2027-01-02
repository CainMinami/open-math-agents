-- corrects: mo-496974
import Mathlib

/-!
# 有限子群能否检测连通 Lie 群主丛的所有非零特征类？

原题 https://mathoverflow.net/questions/496974 最后一问没有限定系数。
这里取任意常系数阿贝尔群 A，特征类按通常意义取自 Hⁿ(BG; A)。
这个量词很重要，限定整系数或有限系数会得到不同的问题。

采用分类空间的 bar 模型。在群的 nerve 的第 p 层 Gᵖ 上取正规化的奇异立方上链，
再取双复形的总复形。水平方向是各面拉回的交错和，竖直方向是立方边界的对偶。
这个模型保留了 G 的拓扑。具体地，BG 取 nerve 的厚几何实现，双次数 (p,q)
对应标准 p 单形与奇异 q 维立方的乘积。按单形维数过滤，逐层的相对链复形
由 Gᵖ 的奇异链复形平移 p 次给出。参见 Segal, Classifying spaces and spectral sequences。
有限子群的限制由各层的包含映射逐坐标诱导。
直接在代表元上表述非零性，即闭且不属于余边界。
-/

namespace OMA.S_mo_496974_c2

open scoped Manifold ContDiff

noncomputable section

abbrev Cube (q : ℕ) := Fin q → unitInterval

/-- 在 Gᵖ 中的奇异 q 维立方。 -/
abbrev Cell (G : Type) [TopologicalSpace G] (p q : ℕ) := Fin p → C(Cube q, G)

/-- n 次总上链只读取 p + q = n 的分量。 -/
abbrev Cochains (G A : Type) [TopologicalSpace G] :=
  ∀ p q : ℕ, Cell G p q → A

variable {G A : Type} [TopologicalSpace G] [AddCommGroup A]

/-- 在不依赖某一立方坐标的退化立方上取零。 -/
def Normalized (c : Cochains G A) : Prop :=
  ∀ p q (x : Cell G p q) (i : Fin q),
    (∀ u v : Cube q, (∀ j, j ≠ i → u j = v j) → ∀ k, x k u = x k v) →
    c p q x = 0

def face {q : ℕ} (i : Fin (q + 1)) (t : unitInterval) : C(Cube q, Cube (q+1)) :=
  ⟨fun u => Fin.insertNth (α := fun _ => unitInterval) i t u,
    continuous_const.finInsertNth i continuous_id⟩

def vertical (c : Cochains G A) : Cochains G A
  | _, 0, _ => 0
  | p, q+1, x => ∑ i : Fin (q+1), (-1 : ℤ) ^ i.val •
      (c p q (fun k => (x k).comp (face i 1)) - c p q (fun k => (x k).comp (face i 0)))

variable [Group G] [IsTopologicalGroup G]

/-- 两个外面分别删去首项和末项，内面将相邻两项相乘。 -/
def barFace {p q : ℕ} (x : Cell G (p+1) q) (i : Fin (p+2)) : Cell G p q :=
  fun j => if j.val + 1 < i.val then x j.castSucc
    else if j.val + 1 = i.val then x j.castSucc * x j.succ else x j.succ

def horizontal (c : Cochains G A) : Cochains G A
  | 0, _, _ => 0
  | p+1, q, x => ∑ i : Fin (p+2), (-1 : ℤ) ^ i.val • c p q (barFace x i)

def differential (c : Cochains G A) : Cochains G A :=
  fun p q x => horizontal c p q x + (-1 : ℤ) ^ p • vertical c p q x

def ClosedIn (n : ℕ) (c : Cochains G A) : Prop :=
  ∀ p q, p + q = n + 1 → ∀ x, differential c p q x = 0

def ExactIn (n : ℕ) (c : Cochains G A) : Prop :=
  ∃ b : Cochains G A, Normalized b ∧ ∀ p q, p + q = n → ∀ x, c p q x = differential b p q x

def restrict (F : Subgroup G) (c : Cochains G A) : Cochains F A :=
  fun p q x => c p q fun k => (⟨Subtype.val, continuous_subtype_val⟩ : C(F, G)).comp (x k)

end

/-- 对任意连通实 Lie 群，任意非零普通特征类是否在某个有限子群上仍非零？ -/
theorem main :
    ∀ (d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [SecondCountableTopology G] [ConnectedSpace G]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
      (A : Type) [AddCommGroup A] (n : ℕ) (c : Cochains G A),
      Normalized c → ClosedIn n c → ¬ ExactIn n c →
      ∃ F : Subgroup G, Finite F ∧ ¬ ExactIn n (restrict F c) := by
  sorry

end OMA.S_mo_496974_c2
