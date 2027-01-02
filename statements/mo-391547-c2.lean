-- corrects: mo-391547
import Mathlib

/-!
# 游程排序前后的峰值分布
原题 https://mathoverflow.net/questions/391547

用插入坐标表示排列。第 x 个坐标 p 指示在当前字中紧随 p 插入 x，
0 表示最前端。定理第一部分要求这种表示与 1 到 n 的通常排列一一对应。

插入 x 后，只有后续再次在 p 后插入，才能改变 x 的左邻。此时新左邻
大于 x。因此 x 开始一个新的极大连续递增游程，当且仅当 p 为 0 或在
剩余坐标中再次出现。类似地，x 结束游程当且仅当剩余坐标中没有 x。

普通峰值是有上升左边、在游程末端且不在全字末尾的值。将游程按首项
递增拼接后，峰值必在原游程末端。设其游程首项为 h，则成为峰值等价于
存在另一首项 k 满足 h < k < x，因为紧随该游程的是首项大于 h 的
游程中首项最小者。单元素游程不会成为峰值。证明中用到这个判据。
文中的示例在 3 与 6 之间分段有误，这里
使用极大连续递增段的定义。
-/

namespace OMA.S_mo_391547_c2

def Valid : ℕ → List ℕ → Prop
  | _, [] => True
  | x, p :: ps => p < x ∧ Valid (x+1) ps

def Code (n : ℕ) := {c : List ℕ // c.length = n ∧ Valid 1 c}

def Words (n : ℕ) := {w : List ℕ // w.Perm (List.range' 1 n)}

/-- 紧随 p 插入 x，约定 0 是左端的哨兵。 -/
def put (p x : ℕ) (w : List ℕ) : List ℕ :=
  if p = 0 then x :: w else
    w.takeWhile (· != p) ++ p :: x :: (w.dropWhile (· != p)).tail

def decode : ℕ → List ℕ → List ℕ → List ℕ
  | _, w, [] => w
  | x, w, p :: ps => decode (x+1) (put p x w) ps

/-- 原字中紧邻的上升边 i → j。用 0 对齐两个列表，并排除哨兵边。 -/
def Asc (w : List ℕ) (i j : ℕ) : Prop :=
  i ≠ 0 ∧ i < j ∧ (i, j) ∈ (0 :: w).zip w

def RunStart (w : List ℕ) (k : ℕ) : Prop :=
  k ∈ w ∧ ¬ ∃ a, Asc w a k

/-- 从游程首项沿连续上升边到达 x。 -/
def InRun (w : List ℕ) (k x : ℕ) : Prop :=
  RunStart w k ∧ Relation.ReflTransGen (Asc w) k x

/-- 在排列中，有上升左边且无上升右边的非末项恰为峰值。 -/
def PV (w : List ℕ) : Set ℕ :=
  {x | x ∈ w ∧ (∃ a, Asc w a x) ∧ (¬ ∃ b, Asc w x b) ∧ w.getLast?.getD 0 ≠ x}

/-- 游程首项。对排列中的每个值，沿上升边回溯得到唯一的首项。 -/
noncomputable def runHead (w : List ℕ) (i : ℕ) : ℕ :=
  sInf {k | InRun w k i}

/-- 按 (游程首项, 值) 的字典序排序。第二关键字维持各递增游程内部的顺序。 -/
noncomputable def runsort (w : List ℕ) : List ℕ :=
  w.mergeSort (fun i j => decide (runHead w i < runHead w j ∨
    (runHead w i = runHead w j ∧ i ≤ j)))

/-- 在新游程开始且插入点不是末端时交换两个位置的标签。 -/
def relabel (x last : ℕ) (σ : Equiv.Perm ℕ) (p : ℕ) (ps : List ℕ) : Equiv.Perm ℕ :=
  if (p = 0 ∨ p ∈ ps) ∧ p ≠ last then (Equiv.swap last x).trans σ else σ

/-- 固定换标规则给出的双射，无需在等势的统计类之间任选配对。 -/
def transport : ℕ → ℕ → Equiv.Perm ℕ → List ℕ → List ℕ
  | _, _, _, [] => []
  | x, last, σ, p :: ps =>
    σ p :: transport (x+1) (if p = last then x else last) (relabel x last σ p ps) ps

theorem main : ∀ n : ℕ, ∃ D : Code n ≃ Words n,
    (∀ c : Code n, (D c).val = decode 1 [] c.val) ∧
    ∃ F : Equiv.Perm (Words n),
      (∀ c : Code n, (D.symm (F (D c))).val = transport 1 0 (Equiv.refl ℕ) c.val) ∧
      ∀ w : Words n, PV w.val = PV (runsort (F w).val) := by
  sorry

end OMA.S_mo_391547_c2
