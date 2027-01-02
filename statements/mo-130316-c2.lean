-- corrects: mo-130316
import Mathlib

/-!
# 正差 3^a − 2^b 的表示次数序列

https://mathoverflow.net/questions/130316

这里回答原帖最后两问。零项的自然密度为 1，任意远处都有任意长的
连续零段，而两个相邻位置不能同时为 1。用扩展自然数计数，以免把
无穷多个表示误计为零。指数和序列下标均取正整数。
-/

namespace OMA.S_mo_130316_c2

open Filter Topology

noncomputable def f (n : ℕ) : ℕ∞ :=
  {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ 3 ^ p.1 = 2 ^ p.2 + n}.encard

theorem main :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter fun n => f n = 0).card : ℝ) / (N : ℝ))
      atTop (𝓝 1) ∧
    (∀ L R : ℕ, ∃ s : ℕ, R < s ∧ ∀ i : ℕ, i < L → f (s + i) = 0) ∧
    (∀ n : ℕ, 0 < n → ¬ (f n = 1 ∧ f (n + 1) = 1)) := by
  sorry

end OMA.S_mo_130316_c2
