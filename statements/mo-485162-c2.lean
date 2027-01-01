-- corrects: mo-485162
import Mathlib

namespace OMA.S_mo_485162_c2

/-!
MathOverflow 485162. 闭式允许自然数幂、整除和取余。
把两行二项式系数分别按基数 q 编码，移除已知的中心项。
乘积的第 n+k 位给出所有非中心配对的贡献。取 k = n 即得倍增公式。
不需要额外输入 B(n-k)，也不假设大整数运算具有常数成本。
-/

def B (n : ℕ) : ℕ := Nat.choose (2 * n) n

def offCenter (q n b : ℕ) : ℕ := (q + 1) ^ (2 * n) - b * q ^ n

def addition (n k a b : ℕ) : ℕ :=
  let q := 4 ^ (n + k) + 1
  a * b + (offCenter q n a * offCenter q k b / q ^ (n + k)) % q

theorem main :
    (∀ n k : ℕ, B (n + k) = addition n k (B n) (B k)) ∧
    (∀ n : ℕ, B (2 * n) = addition n n (B n) (B n)) := by
  sorry

end OMA.S_mo_485162_c2
