-- corrects: oeis-a001953
import Mathlib

/-!
Clark Kimberling 于 2014-10-05 在 https://oeis.org/A001953 和
https://oeis.org/A049473 所列的猜想。尾和取 ζ(3) 的级数定义，
a 为 A049473，前向差分的位置从 0 开始。
-/
namespace OMA.S_oeis_a001953_c2

noncomputable def a (n : ℕ) : ℕ := ⌊(n : ℝ) / Real.sqrt 2 + 1/2⌋₊

noncomputable def s (m : ℕ) : ℝ := ∑' k : ℕ, 1 / ((m : ℝ) + k + 1)^3

noncomputable def beatty (b : ℝ) (k : ℕ) : ℕ := ⌊((k : ℝ) + 1/2) * b⌋₊

theorem main :
    (∀ n : ℕ, 1 ≤ n → s (a n) < 1 / (n : ℝ)^2 ∧ 1 / (n : ℝ)^2 < s (a n - 1)) ∧
    (∀ n : ℕ, let d := a (n+1) - a n
      (d = 0 ∨ d = 1) ∧
      (d = 0 ↔ ∃ k, beatty (2 + Real.sqrt 2) k = n) ∧
      (d = 1 ↔ ∃ k, beatty (Real.sqrt 2) k = n)) := by sorry

end OMA.S_oeis_a001953_c2
