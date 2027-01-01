-- corrects: oeis-a289026
import Mathlib

/-!
OEIS A289026, Clark Kimberling, https://oeis.org/A289026 (CC BY-SA 4.0).
按 A289025 的不动点方程从左向右生成。false 表示 0，true 表示 1。
首对 00 产生 0010，此后每次读取已生成前缀中的下一对并追加其像。
每块至少有两个零且没有相邻的 1，各块均以 0 开头，因此不会读到 11。
原猜想的严格上界在前两项取等，以下精确刻画这两个例外。
-/

namespace OMA.S_oeis_a289026_c2

open Filter Topology

def block : Bool → Bool → List Bool
  | false, false => [false, false, true, false]
  | false, true => [false, true, false]
  | true, false => [false, false, true]
  | true, true => []

/-- A289025 的前 k 个输出块。 -/
def word : ℕ → List Bool
  | 0 => []
  | 1 => block false false
  | k + 2 =>
    let w := word (k + 1)
    w ++ block w[2 * (k + 1)]! w[2 * (k + 1) + 1]!

def zeros (w : List Bool) (m : ℕ) : ℕ := (w.take m).count false

/-- 前 n 块足以确定第 n 个零的位置，位置从 1 起算。 -/
noncomputable def a (n : ℕ) : ℕ := sInf {m | n ≤ zeros (word n) m}

theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.sqrt 2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < Real.sqrt 2 - (a n : ℝ) / n ∧
      Real.sqrt 2 - (a n : ℝ) / n ≤ -1 + Real.sqrt 2 ∧
      (Real.sqrt 2 - (a n : ℝ) / n = -1 + Real.sqrt 2 ↔ n ≤ 2) := by sorry

end OMA.S_oeis_a289026_c2
