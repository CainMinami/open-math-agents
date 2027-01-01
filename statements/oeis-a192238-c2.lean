-- corrects: oeis-a192238
import Mathlib

/-!
https://oeis.org/A192238 指向 A192232 的约化规则。标题与程序给出不同的乘积。
按偏移量 1，标题从 x 开始，程序从空积开始且跳过 x+1。
分别判定 Mathar 猜想在两种定义下的真值，均从首个合法下标 3 起算。
-/
namespace OMA.S_oeis_a192238_c2

/-- 用 (c,b) 表示 c+b*x。乘以 x+k 并将 x² 替换为 x+1。 -/
def step (k : ℤ) (r : ℤ × ℤ) : ℤ × ℤ :=
  (k * r.1 + r.2, r.1 + (k + 1) * r.2)

/-- 标题中的 n 个因子 x(x+1)…(x+n-1) 逐次约化。 -/
def product : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => step n (product n)

/-- 条目程序中的 p(n,x) 逐次约化。 -/
def program : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | n + 2 => step (n + 2) (program (n + 1))

def recurrence (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    a n + 2 * (-(n : ℤ) + 1) * a (n - 1) +
      ((n : ℤ) ^ 2 - 3 * n + 1) * a (n - 2) = 0

theorem main : recurrence (fun n => (product n).1) ∧
    ¬ recurrence (fun n => (program (n - 1)).1) := by sorry

end OMA.S_oeis_a192238_c2
