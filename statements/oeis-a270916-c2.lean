-- corrects: oeis-a270916
import Mathlib

/-!
https://oeis.org/A270916 与 https://oeis.org/A270582
R. J. Mathar 的移位等式及其余量恒等式。两列均从 1 开始。
A270582 的注释误写 floor，此处依照其程序与示例使用上取整。
严格贪心条件与上取整的一致性来自缩放余量的无理性。
-/
namespace OMA.S_oeis_a270916_c2

noncomputable def r (n : ℕ) : ℝ := 1 / (n * Real.sqrt 2)

noncomputable def pick (s : ℝ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ s + r n / m < 1}

noncomputable def S : ℕ → ℝ
  | 0 => 0
  | n + 1 => S n + r (n + 1) / pick (S n) (n + 1)

noncomputable def a (n : ℕ) := pick (S (n - 1)) n

noncomputable def w (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

noncomputable def f : ℕ → ℝ
  | 0 => Real.sqrt 2 - 1
  | k + 1 => f k - w (k + 1) / ⌈w (k + 1) / f k⌉₊

noncomputable def b (k : ℕ) := ⌈w k / f (k - 1)⌉₊

theorem main : a 1 = 1 ∧ ∀ k : ℕ,
    0 < f k ∧ Irrational (f k) ∧ Real.sqrt 2 * (1 - S (k + 1)) = f k ∧
    a (k + 2) = b (k + 1) := by sorry

end OMA.S_oeis_a270916_c2
