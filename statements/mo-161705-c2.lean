-- corrects: mo-161705
import Mathlib

/-!
# 一元有理分圆完备化中的对数

采用 Manin 的分圆邻域，先将系数扩至 ℚ，再取逆极限。
这与对整系数完备化作张量积是不同的构造。以多项式代表元表示
解析函数，两个代表族逐层同余时表示同一个函数。模 (1-X^n)^(k+1)
记录所有 n 次单位根处直到 k 阶的展开。两组模数的互相整除性
说明这确实给出了 Habiro 的邻域系。微分使精度降低一阶。
对数取在每个单位根都为零的分支，即在该邻域展开 log(X^n)/n。
参考 Manin, Cyclotomy and analytic geometry over F₁, §2.
-/

namespace OMA.S_mo_161705_c2
open Polynomial

noncomputable def habiro : ℕ → ℚ[X]
  | 0 => 1
  | j + 1 => habiro j * (1 - X ^ (j + 1))

noncomputable def u (n : ℕ) : ℚ[X] := 1 - X ^ n

abbrev Family := ℕ → ℕ → ℚ[X]

def Analytic (f : Family) : Prop :=
  ∀ n m k l : ℕ, 0 < n → 0 < m → n ∣ m → k ≤ l →
    u n ^ (k + 1) ∣ f m l - f n k

def IsLog (f : Family) : Prop :=
  Analytic f ∧ ∀ n k : ℕ, 0 < n →
    u n ∣ f n k ∧ u n ^ k ∣ X * derivative (f n k) - 1

noncomputable def logarithm : Family
  | _, 0 => 0
  | n, k + 1 => logarithm n k -
      C (((n : ℚ) * (k + 1 : ℕ))⁻¹) * u n ^ (k + 1)

theorem main :
    (∀ j : ℕ, ∃ n k : ℕ, 0 < n ∧ habiro j ∣ u n ^ (k + 1)) ∧
    (∀ n k : ℕ, 0 < n → ∃ j, u n ^ (k + 1) ∣ habiro j) ∧
    IsLog logarithm ∧
    (∀ f : Family, IsLog f → ∀ n k : ℕ, 0 < n →
      u n ^ (k + 1) ∣ f n k - logarithm n k) := by sorry

end OMA.S_mo_161705_c2
