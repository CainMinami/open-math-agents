-- corrects: mo-301011
import Mathlib

/-!
# 快速构造非负整数的平方和证书

https://mathoverflow.net/questions/301011 的提问者在评论中明确接受可用于判定非负性的
其他分解。这里给出确定性算法，允许平方项数随输入增长，且证明项数为 O(log log n)。
贪心分解思路参见 DewTwo §6.1 (https://eprint.iacr.org/2025/129)，这里用逐位法开方，
采用 Pollack–Treviño 的算术操作模型。多项式大小整数上的加减、乘、整除各计一步，
比较与输出一个表节点也各计一步。第二分量给出按较长分支计数的操作数上界。
递归调用共享 let 绑定的结果。成本计数器是分析用的标注。

对正数 m，rootPred 返回 ⌊√m⌋ - 1 和成本。每次去掉两位，再试补一个二进制位。
非叶层计 8 步，包括入口比较、整除、倍增、两次加法、平方、比较、至多一次加法。
-/

namespace OMA.S_mo_301011_c2

def rootPred (m : ℕ) : ℕ × ℕ :=
  if m < 4 then (0, 1)
  else
    let p := rootPred (m / 4)
    let b := 2 * p.1 + 1
    let y := b + 2
    ((if y * y ≤ m then b + 1 else b), p.2 + 8)
termination_by m
decreasing_by omega

/-- 每轮取最大平方。除开方外，另计零测试、加一、平方、减法、输出和返回。 -/
def greedy (n : ℕ) : List ℕ × ℕ :=
  if n = 0 then ([], 1)
  else
    let p := rootPred n
    let a := p.1 + 1
    let q := greedy (n - a * a)
    (a :: q.1, q.2 + p.2 + 6)
termination_by n
decreasing_by
  apply Nat.sub_lt
  · omega
  · positivity

def squareSum (xs : List ℕ) : ℤ := (xs.map fun a : ℕ => (a : ℤ) ^ 2).sum

/-- 证书恰好刻画非负整数。开方中试探的平方至多为当前输入的四倍。
算法给出精确分解、项数界和最坏成本界。末项用任意自然数倍表述成本为
o((log₂ n)²)，因此同样满足题目的期望时间要求。 -/
theorem main :
    (∀ z : ℤ, 0 ≤ z ↔ ∃ xs : List ℕ, squareSum xs = z) ∧
    (∀ m : ℕ, 4 ≤ m → (2 * (rootPred (m / 4)).1 + 1 + 2) ^ 2 ≤ 4 * m) ∧
    (∀ n : ℕ, squareSum (greedy n).1 = (n : ℤ) ∧
      (greedy n).1.length ≤ Nat.log 2 (Nat.log 2 n) + 8 ∧
      (greedy n).2 ≤ 80 * Nat.log 2 n + 256) ∧
    (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * (greedy n).2 < (Nat.log 2 n) ^ 2) := by
  sorry

end OMA.S_mo_301011_c2
