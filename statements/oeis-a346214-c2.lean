-- corrects: oeis-a346214
import Mathlib

/-!
OEIS A346214，Geoffrey Critzer 的余指数猜想。
二元矩阵用其在标准坐标空间上的线性自映射表示。有限公式的范围修正为
2j < n，此时指数 n − j 严格大于维数的一半。
A002884 用一般线性群阶的乘积公式表示。有限等式清除分母，避免负指数截断。
https://oeis.org/A346214
-/

namespace OMA.S_oeis_a346214_c2

abbrev V (n : ℕ) := Fin n → ZMod 2
abbrev BinaryMatrix (n : ℕ) := Module.End (ZMod 2) (V n)

def glOrder (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (2 ^ n - 2 ^ i)

noncomputable def nilpotents (n : ℕ) : ℕ :=
  Nat.card {A : BinaryMatrix n // IsNilpotent A}

/-- 正指数 k 恰为使 A 的幂为零的最小正整数。 -/
noncomputable def table (n k : ℕ) : ℕ :=
  Nat.card {A : BinaryMatrix n // 0 < k ∧ A ^ k = 0 ∧ A ^ (k-1) ≠ 0}

noncomputable def probability (n j : ℕ) : ℝ :=
  if j < n then (table n (n-j) : ℝ) / nilpotents n else 0

theorem main :
    (∀ j : ℕ, Filter.Tendsto (fun n : ℕ => probability n j) Filter.atTop
      (nhds ((∏' i : ℕ, (1 - (1 : ℝ) / 2 ^ (i+1))) *
        (2 : ℝ) ^ ((Nat.dist j 1) ^ 2) / (glOrder j : ℝ)))) ∧
    (∀ n j : ℕ, 2 * j < n →
      table n (n-j) * glOrder j * 2 ^ n =
        glOrder n * 2 ^ ((Nat.dist j 1) ^ 2)) := by
  sorry

end OMA.S_oeis_a346214_c2
