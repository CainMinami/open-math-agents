-- corrects: oeis-a125758
import Mathlib

/-!
[OEIS A125758](https://oeis.org/A125758) 的正整数不动点猜想，参见 A125757。

`Nat.digits 2 m` 已将通常的二进制写法按低位到高位排列。
从左到右依次执行这些操作，正整数编码的最后一步必为 `3x + 1`。
例如 `m = 4` 对应 `[0, 0, 1]`，把 4 依次变为 2、1、4。
-/

namespace OMA.S_oeis_a125758_c2

/-- 在实数上按指定的二进制位执行一步，不限制输入的奇偶性。 -/
noncomputable def step (x : ℝ) (bit : ℕ) : ℝ :=
  if bit = 0 then x / 2 else 3 * x + 1

/-- 低位先执行，保留通常二进制写法中的所有尾零。 -/
noncomputable def f (m : ℕ) (x : ℝ) : ℝ :=
  (Nat.digits 2 m).foldl step x

theorem main : ∀ k : ℕ, 0 < k →
    ((∃ m : ℕ, 0 < m ∧ f m (k : ℝ) = k) ↔
      k % 9 = 4 ∨ k % 9 = 7) := by sorry

end OMA.S_oeis_a125758_c2
