-- corrects: oeis-a285135
import Mathlib

/-!
来源 https://oeis.org/A285135 和 https://oeis.org/A285133，Clark Kimberling。
偶数次迭代构成递增的前缀链。用某个偶数次迭代中的前缀刻画极限词中
第 n 个 1 的位置，两个下标均从 1 开始。证明比值极限，并证明原猜想的
严格下界在任意远处仍会失效。
-/

namespace OMA.S_oeis_a285135_c2
open Filter

def sigma : Bool → List Bool
  | false => [true, false]
  | true => [false, false, false, true]

def word : ℕ → List Bool
  | 0 => [false]
  | k + 1 => (word k).flatMap sigma

def Position (n i : ℕ) : Prop :=
  ∃ (k : ℕ) (p : List Bool), (p ++ [true]).IsPrefix (word (2*k)) ∧
    p.count true + 1 = n ∧ p.length + 1 = i

theorem main : ∃ a : ℕ → ℕ,
    (∀ n ≥ 1, ∀ i, Position n i ↔ i = a n) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds (1 + Real.sqrt 3)) ∧
    (∀ N : ℕ, ∃ n ≥ 1, N ≤ n ∧ (n : ℝ) * (1 + Real.sqrt 3) - a n < -1) := by
  sorry

end OMA.S_oeis_a285135_c2
