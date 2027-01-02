-- corrects: oeis-a182372
import Mathlib

/-!
# OEIS A182372 与 Arndt 猜想
https://oeis.org/A182372

A227134 和 A227135 分别从类别 0 和 1 开始。相同大小的部件按类别
从 0 到 1 排列，因此只有类别 0 后面允许重复同一大小。
两类分别计入空分拆，符合三个条目在零点的取值。
-/

namespace OMA.S_oeis_a182372_c2

/-- 周长为至少缺少一个邻居的所有元素之和，零没有前驱。 -/
def perimeter (s : Finset ℕ) : ℕ :=
  ∑ i ∈ s, if 0 < i ∧ i - 1 ∈ s ∧ i + 1 ∈ s then 0 else i

/-- 按非降序列出部件，下一项的类别为 t，大小至少为 b。
类别每步翻转，类别 1 之后大小严格上升。 -/
def alternating (t : Bool) (b : ℕ) : List ℕ → Prop
  | [] => True
  | x :: xs => b ≤ x ∧ alternating (!t) (if t then x + 1 else x) xs

noncomputable def partitions (t : Bool) (n : ℕ) : ℕ :=
  {xs : List ℕ | alternating t 1 xs ∧ xs.sum = n}.ncard

/-- 对所有周长，有限非负整数集的个数等于两类交替分拆数之和。 -/
theorem main : ∀ n : ℕ, {s : Finset ℕ | perimeter s = n}.ncard =
    partitions false n + partitions true n := by
  sorry

end OMA.S_oeis_a182372_c2
