-- corrects: oeis-a051159
import Mathlib

/-!
Beck 猜想（https://oeis.org/A051159）。按社区勘误，变量为交替符号
−1, 1, −1, …，对角线取 https://oeis.org/A057077 左移一项。
elementary 按是否选取最后一个变量递推计算第 k 个初等对称多项式。
矩阵从零编号，乘法按行有限求和，绝对值逐项计算。
-/
namespace OMA.S_oeis_a051159_c2

open Finset

def elementary (x : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => elementary x n (k + 1) + x (n + 1) * elementary x n k

def U := elementary (fun j => (-1 : ℤ) ^ j)

def T (n k : ℕ) : ℤ := ((n % 2).choose (k % 2) * (n / 2).choose (k / 2) : ℕ)

def V (n k : ℕ) : ℤ := if n = k then (-1 : ℤ) ^ ((k + 1) / 2) else 0

def identityEntry (n k : ℕ) : ℤ := if n = k then 1 else 0

def triangularProduct (A B : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1), A n j * B j k

theorem main :
    (∀ n k, triangularProduct U U n k = identityEntry n k) ∧
    (∀ n k, T n k = triangularProduct U V n k) ∧
    (∀ n k, triangularProduct T (triangularProduct V U) n k = identityEntry n k ∧
      triangularProduct (triangularProduct V U) T n k = identityEntry n k) ∧
    (∀ n k, |T n k| = |U n k|) := by
  sorry

end OMA.S_oeis_a051159_c2
