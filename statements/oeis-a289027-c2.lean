-- corrects: oeis-a289027
import Mathlib

/-!
https://oeis.org/A289027 及 https://oeis.org/A289025

用位置递推表示从 00 开始的固定点。00、01、10 分别变为 0010、010、001。
各块以 0 开始且只含一个 1，所以不会出现相邻的 1。第 n 块的 1
至少在位置 3(n-1)+2，故读入前 2n 位时只需查询前 n-1 个位置
（首块为 0010）。以位置 0 作哨兵，m 为已读到的最后一个 1 的编号。
前 n 块共长 4n-m，只有输入对为 10 时第 n 个 1 才在块末，
这恰好对应第 m 个位置为 2n-1。该递推逐块确定整个固定点。
-/
namespace OMA.S_oeis_a289027_c2
open Filter Topology

def lastIndex (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ((Finset.range n).filter (fun k => f k ≤ 2*n)).sup id

def a : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let f := fun k => if _h : k < n+1 then a k else 0
    let m := lastIndex (n+1) f
    4*(n+1) - m - (if f m + 1 = 2*(n+1) then 0 else 1)
termination_by n => n

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (2 + Real.sqrt 2)) ∧
    (∀ n : ℕ, 1 ≤ n → -1 < 2 + Real.sqrt 2 - (a n : ℝ) / n ∧
      2 + Real.sqrt 2 - (a n : ℝ) / n ≤ -1 + Real.sqrt 2) ∧
    ∀ n : ℕ, 2 ≤ n → 2 + Real.sqrt 2 - (a n : ℝ) / n < -1 + Real.sqrt 2 := by sorry

end OMA.S_oeis_a289027_c2
