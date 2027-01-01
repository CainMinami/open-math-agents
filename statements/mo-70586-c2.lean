-- corrects: mo-70586
import Mathlib

/-!
# 从 Young 格的路径平方和推导 Stirling 公式

https://mathoverflow.net/questions/70586

用从第 0 行起、末尾补零的行长序列表示分拆。环境空间取整数序列以方便做减法。
从零序列出发，每步只在首行或严格短于上一行的行末加一格，故可达序列正是
Young 图。已有 n 格时至多有 n 个非空行，因此只须考虑行号 0 到 n。
`parts` 用集合消除重复终点，`dim` 则按最后一步累加所有路径的重数。
目标同时给出平方和的递推、平方和本身的渐近式及其阶乘推论。
-/

namespace OMA.S_mo_70586_c2

open Finset Filter Real
open scoped Topology
noncomputable section

abbrev Shape := ℕ → ℤ

def box (i : ℕ) : Shape := fun j => if j = i then 1 else 0

def addable (x : Shape) : ℕ → Prop
  | 0 => True
  | i + 1 => x (i + 1) < x i

open Classical in
def parts : ℕ → Finset Shape
  | 0 => {0}
  | n + 1 => (parts n).biUnion fun x =>
      ((range (n + 1)).filter (addable x)).image fun i => x + box i

open Classical in
def up (k : ℕ) (f : Shape → ℝ) (x : Shape) : ℝ :=
  ∑ i ∈ range k, if addable x i then f (x + box i) else 0

open Classical in
def delta (y x : Shape) : ℝ := if x = y then 1 else 0

def dim : ℕ → Shape → ℝ
  | 0 => delta 0
  | n + 1 => fun y => ∑ x ∈ parts n, dim n x * up (n + 1) (delta y) x

def mass (n : ℕ) : ℝ := ∑ x ∈ parts n, dim n x ^ 2

def scale (n : ℕ) : ℝ := √(2 * n : ℝ) * ((n : ℝ) / exp 1) ^ n

theorem main :
    (∀ (n : ℕ) (x : Shape), x ∈ parts n ↔
      (∀ i, x (i+1) ≤ x i) ∧ (∀ j ≥ n, x j = 0) ∧ (∑ i ∈ range n, x i) = (n : ℤ)) ∧
    (∀ n : ℕ, mass (n + 1) = (n + 1 : ℝ) * mass n) ∧
    Tendsto (fun n => mass n / scale n) atTop (𝓝 (√π)) ∧
    (∀ n : ℕ, mass n = (n.factorial : ℝ)) ∧
    Tendsto (fun n : ℕ => (n.factorial : ℝ) / scale n) atTop (𝓝 (√π)) := by
  sorry

end
end OMA.S_mo_70586_c2
