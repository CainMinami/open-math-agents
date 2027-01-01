-- corrects: oeis-a266794
import Mathlib

/-!
[OEIS A266794](https://oeis.org/A266794), Robert Price，Colin Barker 的三个猜想。
按 Wolfram 邻域编号，61 的置位编号为 0、2、3、4、5。
整条整数线同步演化，背景也随之改变。仅在计数时截取闭区间 [-n,n]。
通式和递推的所有减法均在整数中计算（下标除外）。
生成函数的分母常数项为 1，故用交叉相乘表述。
保留原条目的递推范围以检验其真伪。第 8 项为 12，但 2 × 8 − 5 = 11。
生成函数分子中的八次项恰好记录了这一个单位的偏差。
-/
namespace OMA.S_oeis_a266794_c2

open PowerSeries

def rule (l c r : Bool) : Bool :=
  match l, c, r with
  | false, false, false | false, true, _ | true, false, _ => true
  | _, _, _ => false

def row : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => rule (row n (i - 1)) (row n i) (row n (i + 1))

noncomputable def a (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)).filter (fun i => row n i = false)).card

theorem main :
    (∀ n : ℕ, 4 < n → a n = (n : ℤ) + (-1 : ℤ) ^ n * ((n : ℤ) - 4)) ∧
    (∀ n : ℕ, 7 < n → a n = 2 * a (n - 2) - a (n - 4)) ∧
    PowerSeries.mk a * ((1 - X) ^ 2 * (1 + X) ^ 2) =
      X * (1 + 3 * X - X ^ 3 + X ^ 4 + X ^ 5 - 2 * X ^ 6 + X ^ 7) := by sorry

end OMA.S_oeis_a266794_c2
