-- corrects: mo-10885
import Mathlib

/-!
# 度量锥上的指数积分

原题 https://mathoverflow.net/questions/10885
用严格上三角的独立坐标和乘积 Lebesgue 测度，允许相异点间距离为零。
令 m = n.choose 2。每次剪切都把当前区域分成两块，且不改变体积。
在各个最终的正交象限上，列和 w 给出各坐标的指数权重，贡献为
(∏ᵢ 1/wᵢ) / rate^m。由此只需对有理数乘积求有限和。
分块数可能随 n 快速增长。三点和四点的化简值另由割向量直接推出。
-/
namespace OMA.S_mo_10885_c2
open MeasureTheory Set

abbrev Vec (m : ℕ) := Fin m → ℝ

/-- 按较大的端点分组，每组按较小的端点排序。 -/
def edge {n : ℕ} (i j : Fin n) (h : i < j) : Fin (n.choose 2) :=
  ⟨i.val + j.val.choose 2, by
    calc
      _ < j.val + j.val.choose 2 := Nat.add_lt_add_right h _
      _ = (j.val + 1).choose 2 := by rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
      _ ≤ n.choose 2 := Nat.choose_le_choose 2 j.isLt⟩

/-- 对称延拓并令对角为零后，每个三元组恰需这三个不等式。 -/
def metricCone (n : ℕ) : Set (Vec (n.choose 2)) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ (i j k : Fin n) (h : i < j) (g : j < k),
    let a := x (edge i j h)
    let b := x (edge i k (h.trans g))
    let c := x (edge j k g)
    a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b}

noncomputable def exponentialIntegral (n : ℕ) (rate : ℝ) : ℝ :=
  ∫ x in metricCone n, Real.exp (-rate * ∑ e, x e)

abbrev Row (m : ℕ) := Fin m → ℚ

/-- 每行与距离向量的内积是一个三角不等式的余量。 -/
def triangleRows (n : ℕ) : List (Row (n.choose 2)) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).flatMap fun j ↦
    (List.finRange n).flatMap fun k ↦
      if h : i < j then
        if g : j < k then
          let a := Pi.single (edge i j h) (1 : ℚ)
          let b := Pi.single (edge i k (h.trans g)) (1 : ℚ)
          let c := Pi.single (edge j k g) (1 : ℚ)
          [b + c - a, a + c - b, a + b - c]
        else []
      else []

/-- 列 j 加上列 i 的 c 倍对一条约束或列和的作用。 -/
def shear {m : ℕ} (i j : Fin m) (c : ℚ) (r : Row m) : Row m :=
  (Vector.ofFn (Function.update r j (r j + c * r i))).get

/-- 从系数异号的两列生成两块。每块作一次行列式为一的剪切，
使当前行少一个非零元。每行至多用 m 次剪切和一次删除。
列表保留重数，记录每块的列和。 -/
def weights {m : ℕ} : ℕ → List (Row m) → Row m → List (Row m)
  | 0, _, _ => []
  | _ + 1, [], w => [w]
  | k + 1, r :: rs, w =>
    if hn : (Finset.univ.filter fun j ↦ r j < 0).Nonempty then
      if hp : (Finset.univ.filter fun i ↦ 0 < r i).Nonempty then
        let i := Finset.min' _ hp
        let j := Finset.min' _ hn
        let A := shear i j (-r j / r i)
        let B := shear j i (-r i / r j)
        weights k ((r :: rs).map A) (A w) ++
          weights k ((r :: rs).map B) (B w)
      else []
    else weights k rs w

def metricWeights (n : ℕ) : List (Row (n.choose 2)) :=
  let rows := triangleRows n
  weights ((n.choose 2 + 1) * rows.length + 1) rows (fun _ ↦ 1)

/-- 仅用有理数运算即可求出的系数。 -/
def coefficient (n : ℕ) : ℚ :=
  ((metricWeights n).map (fun w ↦ ∏ i, (w i)⁻¹)).sum

theorem main : ∀ rate : ℝ, 0 < rate →
    (∀ n : ℕ, exponentialIntegral n rate = (coefficient n : ℝ) / rate ^ (n.choose 2)) ∧
    exponentialIntegral 3 rate = 1 / (4 * rate ^ 3) ∧
    exponentialIntegral 4 rate = 1 / (54 * rate ^ 6) := by sorry

end OMA.S_mo_10885_c2
