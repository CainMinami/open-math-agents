-- corrects: oeis-a026163
import Mathlib

/-!
A026163 的 Mathar 递推。来源 https://oeis.org/A026163 和 https://oeis.org/A026148 。
从第 2 行起按从右向左的列号 j = n + 3 - k 存储 A026148。
j = 0 是右侧零边界，故最右项只累加两项。左侧补零，因而第 0 列
保持 1，第 1 列从第 2 行的 1 开始每行递增 1。
-/
namespace OMA.S_oeis_a026163_c2

def row : ℕ → ℤ → ℤ
  | 0, j => if j = 3 then 2 else if j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 then 1 else 0
  | t + 1, j => if j ≤ 0 then 0 else row t (j - 1) + row t j + row t (j + 1)

def T : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k ≤ 1 then 1 else 0
  | t + 2, k => row t ((t : ℤ) + 5 - k)

def a : ℕ → ℤ
  | 0 => 0
  | n + 1 => a n + T (n + 1) n

theorem main : ∀ n : ℕ, 5 ≤ n →
    (-(n + 7 : ℤ) * (3 * (n : ℤ) - 31)) * a n
    - 3 * ((n : ℤ)^2 + 35 * n + 76) * a (n - 1)
    + 2 * (32 * (n : ℤ)^2 + 27 * n - 459) * a (n - 2)
    + (-47 * (n : ℤ)^2 + 286 * n - 204) * a (n - 3)
    - 3 * (37 * (n : ℤ) - 51) * ((n : ℤ) - 2) * a (n - 4) = 0 := by sorry

end OMA.S_oeis_a026163_c2
