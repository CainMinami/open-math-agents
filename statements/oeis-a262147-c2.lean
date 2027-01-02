-- corrects: oeis-a262147
import Mathlib

/-!
Bradley Klee 的 A262147（https://oeis.org/A262147），猜想由 Colin Barker 提出。
按条目所附 Mathematica 算法将层号从零开始计数，偏移量为五步增量从零起的累加值。
严格递增且值域恰为筛选后的集合，表示去重并排序。下标零对应 OEIS 第一项。
最后两个条件分别给出生成级数乘以 (1 - x^6)(1 - 49*x^6) 后的高阶和低阶系数。
此乘积是原条目所列分母的合并形式。
-/
namespace OMA.S_oeis_a262147_c2

def start : ℕ → ℕ
  | 0 => 3
  | i + 1 => 7 * (start i + if i % 2 = 0 then 10 else 26) + 24

def offsets (i : ℕ) : List ℕ :=
  if i % 2 = 0 then [0,10,24,32,40,50] else [0,10,18,26,40,50]

def spiral : Set ℚ :=
  {q | q < 3/8 ∧ ∃ i d : ℕ, d ∈ offsets i ∧
    q = ((start i + d : ℕ) : ℚ) / (8 * 7^(i+1))}

theorem main : ∃ q : ℕ → ℚ, StrictMono q ∧ Set.range q = spiral ∧
    (∀ n, (q (n+12)).num = 50 * (q (n+6)).num - 49 * (q n).num) ∧
    (∀ i : Fin 12, (q i.val).num - (if i.val < 6 then 0 else 50 * (q (i.val-6)).num) =
      (![3,13,115,125,19,141,861,371,1421,931,77,147] : Fin 12 → ℤ) i) := by sorry

end OMA.S_oeis_a262147_c2
