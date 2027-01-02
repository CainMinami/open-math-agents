-- corrects: mo-215584
import Mathlib

/-!
https://mathoverflow.net/questions/215584

按原题 Note 2 的有界假设，输入仅为矩阵、右端和可行点。采用精确实数算术和比较。
一次扫描指一次消元（逐行更新方向矩阵）或一次最小比值检验，不调用 LP 求解器。
第二个返回值累计扫描次数。按稠密矩阵实现，消元每行做 O(n+1) 个内积并更新至多
n 列，比值检验每行至多需要两个内积。定理界定扫描次数，不涉及位复杂度。
-/

namespace OMA.S_mo_215584_c2

noncomputable section

abbrev Pt (n : ℕ) := Fin n → ℝ
abbrev Output (n : ℕ) := List (ℝ × Pt n)

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Pt m)

def row (i : Fin m) : Pt n →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp A.mulVecLin

def poly : Set (Pt n) := {x | ∀ i, row A i x ≤ b i}

/-- 将坐标制表，避免下一步反复展开前一步的表达式。 -/
def tab {α : Type} (f : Fin n → α) : Fin n → α :=
  (Vector.ofFn f).get

/-- 取首个满足条件的列。零列表示没有主元。 -/
def pick (C : Fin n → Pt n) (p : Pt n → Prop) [DecidablePred p] : Pt n :=
  let s := Finset.univ.filter fun j => p (C j)
  if h : s.Nonempty then C (s.min' h) else 0

/-- 主元为零时，按实数的零逆元约定，此映射为恒等映射。 -/
def project (a : Pt n →ₗ[ℝ] ℝ) (u : Pt n) : Pt n →ₗ[ℝ] Pt n :=
  LinearMap.id - a.smulRight ((a u)⁻¹ • u)

/-- 从单位矩阵出发，对每个紧约束做一次列消元。 -/
def columns (x : Pt n) : List (Fin m) → Fin n → Pt n
  | [] => fun j => Pi.single j 1
  | i :: is =>
    let C := columns x is
    if row A i x = b i then
      let u := pick C (fun v => row A i v ≠ 0)
      tab (fun j => tab (project (row A i) u (C j)))
    else C

def direction (x : Pt n) : Pt n :=
  pick (columns A b x (List.finRange m)) (fun v => v ≠ 0)

/-- 有界情形中仅零方向没有阻挡行，此时步长取零。 -/
def travel (x d : Pt n) : ℝ :=
  let s := Finset.univ.filter fun i => 0 < row A i d
  if h : s.Nonempty then s.inf' h (fun i => (b i - row A i x) / row A i d) else 0

/-- 在当前面上寻找顶点，每次移动增加一个独立紧约束。 -/
def vertex : ℕ → Pt n → Pt n × ℕ
  | 0, x => (x, 0)
  | k + 1, x =>
    let d := direction A b x
    if d = 0 then (x, 1) else
      let t := travel A b x d
      let r := vertex k (tab (x + t • d))
      (r.1, 2 + r.2)

def rescale (c : ℝ) (l : Output n) : Output n :=
  l.map fun z => (c * z.1, z.2)

/-- 从顶点经过 x 延伸到更小的面，只在该面上递归。 -/
def splitPoint : ℕ → Pt n → Output n × ℕ
  | 0, x => ([(1, x)], 0)
  | k + 1, x =>
    let v := vertex A b (k + 1) x
    if v.1 = x then ([(1, x)], v.2) else
      let d := x - v.1
      let t := travel A b x d
      let r := splitPoint k (tab (x + t • d))
      ((t / (1 + t), v.1) :: rescale (1 / (1 + t)) r.1, v.2 + 1 + r.2)

def Represents (x : Pt n) (l : Output n) : Prop :=
  (∀ z ∈ l, 0 ≤ z.1 ∧ z.2 ∈ (poly A b).extremePoints ℝ) ∧
  (l.map Prod.fst).sum = 1 ∧ (l.map fun z => z.1 • z.2).sum = x

theorem main : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Pt m) (x : Pt n),
    Bornology.IsBounded (poly A b) → x ∈ poly A b →
    let r := splitPoint A b n x
    Represents A b x r.1 ∧ r.1.length ≤ n + 1 ∧ r.2 ≤ n * (n + 2) := by sorry

end
end OMA.S_mo_215584_c2
