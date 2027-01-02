-- corrects: oeis-a085430
import Mathlib

/-!
# A085430 的奇素数幂项与 McEachen 的整除猜想

来源 https://oeis.org/A085430 （OEIS Foundation，CC BY-SA 4.0）。
沿用父题 @schulzee 的最小维数定义。Schmidt 在 2013 年给出素数项的等式，
所以仅由该等式推出 2025 年的整除猜想是直接的。这里同时要求证明 Morse
在 2026 年所给分拆公式的奇素数幂情形。此时只有一个因子，最小维数
正是 2 模该素数幂的乘法阶。IsLeast 同时断言该维数可达且不能再小。
-/

namespace OMA.S_oeis_a085430_c2

open Matrix

/-- 存在阶恰为 n 的可逆二元矩阵的所有维数。 -/
def dimensions (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ g : GL (Fin m) (ZMod 2), orderOf g = n}

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 →
    (∀ e : ℕ, IsLeast (dimensions (p ^ (e + 1)))
      (orderOf (2 : ZMod (p ^ (e + 1))))) ∧
    (∀ m : ℕ, IsLeast (dimensions p) m → m ∣ p - 1) := by
  sorry

end OMA.S_oeis_a085430_c2
