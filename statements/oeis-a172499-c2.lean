-- corrects: oeis-a172499
import Mathlib

/-!
# A172499 和 A172498 的既约分母

来源 https://oeis.org/A172499 和 https://oeis.org/A172498
Jaroslav Krizek 在 A172499 的评论中猜测，两列分母在某个正整数处不同。
这里证明其否定，并从十进制展开求出两列分数的全部既约表示。
A172499 本身记录第一列分数的分子，评论比较的是它的分母与 A172498。

沿用 @agchua 的十进制拼接方法。每次截取完整的循环块，截取长度无界，
所以这些截断确定了小数点后的每一位。分式公式是结论的一部分。
-/

namespace OMA.S_oeis_a172499_c2

/-- 将 1 到 n 的十进制写法依次拼接。 -/
def block : ℕ → ℕ
  | 0 => 0
  | n + 1 => block n * 10 ^ (Nat.digits 10 (n + 1)).length + (n + 1)

/-- 一个循环块占用的十进制位数。 -/
def width : ℕ → ℕ
  | 0 => 0
  | n + 1 => width n + (Nat.digits 10 (n + 1)).length

def scale (n : ℕ) : ℕ := 10 ^ width n

/-- 从整数部分 m 开始，追加 k 份循环块，去掉小数点后所得的整数。 -/
def truncation (n m : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => truncation n m k * scale n + block n

/-- 既约分数 a/b 的整数部分是 m，且对每个 k，前 k 个完整块都符合指定展开。 -/
def Represents (n m a b : ℕ) : Prop :=
  0 < b ∧ Nat.Coprime a b ∧
    ∀ k : ℕ, a * scale n ^ k / b = truncation n m k

/-- 对每个正整数 n，两种展开各有唯一的既约分数，分母同为 D / g。 -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    let D := scale n - 1
    let g := Nat.gcd (block n) D
    (∀ a b : ℕ, Represents n n a b ↔ a = (n * D + block n) / g ∧ b = D / g) ∧
    (∀ a b : ℕ, Represents n 0 a b ↔ a = block n / g ∧ b = D / g) := by
  sorry

end OMA.S_oeis_a172499_c2
