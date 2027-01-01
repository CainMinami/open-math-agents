-- corrects: oeis-a262148
import Mathlib

/-!
OEIS A262148 和 A262147，Bradley Klee 的算法，Colin Barker 的猜想。
https://oeis.org/A262148 （OEIS Foundation, CC BY-SA 4.0）
每对层从奇数层开始。offset 为层内步长的累积和。
用严格递增的满枚举表达去重和排序，序号从零开始。
生成函数以乘清分母后的形式幂级数恒等式表示。
-/
namespace OMA.S_oeis_a262148_c2

def next (a d : ℕ) := 7 * (a + d) + 24

def first : ℕ → ℕ
  | 0 => 3
  | k+1 => next (next (first k) 10) 26

def spiral (x : ℚ) : Prop :=
  x < 3/8 ∧ ∃ k offset : ℕ,
    (offset ∈ [0,10,24,32,40,50] ∧
      x = ((first k : ℚ) + offset) / (8 * 7^(2*k+1))) ∨
    (offset ∈ [0,10,18,26,40,50] ∧
      x = ((next (first k) 10 : ℚ) + offset) / (8 * 7^(2*k+2)))

open PowerSeries in
theorem main : ∃ q : ℕ → ℚ, StrictMono q ∧ (∀ x, x ∈ Set.range q ↔ spiral x) ∧
    (∀ n, (q (n+6)).den = 49 * (q n).den) ∧
    (mk (fun n => ((q n).den : ℤ)) : PowerSeries ℤ) *
      ((1 - 7*X^3)*(1 + 7*X^3)) =
      56*(1+X+7*X^2+7*X^3+X^4+7*X^5) := by sorry

end OMA.S_oeis_a262148_c2
