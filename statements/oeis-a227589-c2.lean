-- corrects: oeis-a227589
import Mathlib

/-!
OEIS A227589 (Jens Voß). https://oeis.org/A227589

将四个正整数面标号按非降序排列为 l, l+p, l+q, l+r，允许重复。
三元组记录后三个面各出现的次数，第一个面出现 n-x-y-z 次。
每个三元组均可实现，故取像恰好给出所有不同的点数和。
在所有使不同点数和的个数最多的标号中，a(n) 取最小的最大面标号。

保留从 0 开始的序列及两条猜想。按初值 1,4,7,12,... 修正
Colin Barker 所列生成函数的整体符号，分母用 (1-X)^3*(1+X)。
-/

namespace OMA.S_oeis_a227589_c2

open PowerSeries

noncomputable def counts (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let s := Finset.Icc (0 : ℤ) n
  (s ×ˢ s ×ˢ s).filter fun t => t.1 + t.2.1 + t.2.2 ≤ n

noncomputable def sums (n : ℕ) (l p q r : ℤ) : Finset ℤ :=
  (counts n).image fun t => n * l + p * t.1 + q * t.2.1 + r * t.2.2

def valid (l p q r : ℤ) : Prop := 1 ≤ l ∧ 0 ≤ p ∧ p ≤ q ∧ q ≤ r

def maxima (n : ℕ) : Set ℤ :=
  {k | ∃ l p q r : ℤ, valid l p q r ∧ l + r = k ∧
    ∀ L P Q R : ℤ, valid L P Q R → (sums n L P Q R).card ≤ (sums n l p q r).card}

noncomputable def a (n : ℕ) : ℤ := sInf (maxima n)

theorem main :
    (∀ n : ℕ, 1 < n → 2 * a n = (n : ℤ) ^ 2 + 3 * n + 5 - (-1 : ℤ) ^ n) ∧
    (∀ n : ℕ, 5 < n → a n = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    mk a * ((1 - X) ^ 3 * (1 + X)) = X ^ 5 - X ^ 4 - X ^ 2 + 2 * X + 1 := by
  sorry

end OMA.S_oeis_a227589_c2
