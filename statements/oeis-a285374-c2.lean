-- corrects: oeis-a285374
import Mathlib

/-!
OEIS A285374, Clark Kimberling, https://oeis.org/A285374 (CC BY-SA 4.0).
A285373 的替换固定点从 1 开始。每个像块恰有一个 0，且在块末，
故第 n 个 0 的位置就是前 n 个字母的像的总长度。第 n 次迭代已含
至少 n 个字母，且后续迭代只会延长此前缀。

原条目的系数为 √2。这里同时判定原不等式成立的全部正整数，
并证明修订系数 2 + √2 下的同一组严格界。
-/

namespace OMA.S_oeis_a285374_c2

def sigma : Bool → List Bool
  | false => [true, false]
  | true => [true, true, true, false]

def word : ℕ → List Bool
  | 0 => [true]
  | k + 1 => (word k).flatMap sigma

def a (n : ℕ) : ℕ := ((word n).take n |>.flatMap sigma).length

def bounds (r : ℝ) (n : ℕ) : Prop :=
  -4 < (n : ℝ) * r - a n ∧ (n : ℝ) * r - a n < 1

theorem main : ∀ n : ℕ, 1 ≤ n →
    (bounds (Real.sqrt 2) n ↔ n = 1) ∧ bounds (2 + Real.sqrt 2) n := by sorry

end OMA.S_oeis_a285374_c2
