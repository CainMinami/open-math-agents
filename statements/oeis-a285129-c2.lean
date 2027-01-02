-- corrects: oeis-a285129
import Mathlib

/-!
Clark Kimberling, OEIS A285129, https://oeis.org/A285129 (CC BY-SA 4.0).
https://oeis.org/A285128/b285128.txt 的第 1 至 8 项为 1,0,1,0,1,0,1,0。
https://oeis.org/A285129/b285129.txt 的前四项为 2,4,6,8，两表下标均从 1 开始。
从 σ(0) 开始每次应用两次 σ，得到嵌套且长度无界的奇数次迭代。
取首次累计至少 n 个零的前缀长度，即第 n 个零的位置。
原条目只给出 r 的前几位，允许该区间内任意固定实数。
-/

namespace OMA.S_oeis_a285129_c2

def sigma : ℕ → List ℕ
  | 0 => [1, 0]
  | _ => [0, 0, 0, 0]

def oddWord : ℕ → List ℕ
  | 0 => sigma 0
  | k + 1 => ((oddWord k).flatMap sigma).flatMap sigma

def reaches (n i : ℕ) : Prop :=
  ∃ k : ℕ, n ≤ ((oddWord k).take i).count 0

noncomputable def a (n : ℕ) : ℕ := sInf {i : ℕ | reaches n i}

theorem main : ∃ r : ℝ, 13903 / 10000 ≤ r ∧ r < 13904 / 10000 ∧ ∀ n : ℕ, 1 ≤ n →
    -1 < (n : ℝ) * r - a n ∧ (n : ℝ) * r - a n < 1 := by sorry

end OMA.S_oeis_a285129_c2
