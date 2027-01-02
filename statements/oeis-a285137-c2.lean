-- corrects: oeis-a285137
import Mathlib

/-!
OEIS A285137 (Clark Kimberling), https://oeis.org/A285137
A285136 的 1-极限词由从 1 出发的偶次替换得到，false 表示 0，true 表示 1。
两次替换后 1 的像以 1 开头，故这些有限词逐个延伸，长度无界。
以每个有限词中的每个零枚举全部位置。若零之前的词为 w，
则其从 1 起算的序号 n 为 w 中零数加一，a(n) 为 w 的长度加一。
-/

namespace OMA.S_oeis_a285137_c2

def sigma : Bool → List Bool
  | false => [true, false]
  | true => [false, false, false, true]

def expand (w : List Bool) := (w.flatMap sigma).flatMap sigma

def block : ℕ → List Bool
  | 0 => [true]
  | k + 1 => expand (block k)

def rankZero (w : List Bool) := w.count false + 1

noncomputable def errorAt (w : List Bool) : ℝ :=
  (rankZero w : ℝ) * (1 + Real.sqrt (1 / 3)) - (w.length + 1 : ℝ)

theorem main : ∀ (k : ℕ) (w t : List Bool),
    block k = w ++ (false :: t) → -1 < errorAt w ∧ errorAt w < 1 := by sorry

end OMA.S_oeis_a285137_c2
