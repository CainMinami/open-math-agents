-- corrects: mo-434832
import Mathlib

/-!
https://mathoverflow.net/questions/434832

取正整数截点。原题允许选择任意趋于无穷的上界 y，这里给出一个
缓慢增长的单调选择，使双重和与 x 渐近等价。
-/

namespace OMA.S_mo_434832_c2

open Filter Topology Finset

/-- 互素时，ZMod n 中的乘法阶是使 a^d ≡ 1 (mod n) 的最小正整数 d。 -/
noncomputable def weight (a n : ℕ) : ℝ :=
  if Nat.Coprime a n then
    (Nat.gcd n (orderOf (a : ZMod n)) : ℝ) / (orderOf (a : ZMod n) : ℝ)
  else 0

/-- 两层求和分别遍历 1 ≤ a ≤ y 和 1 ≤ n ≤ x。 -/
noncomputable def f (x y : ℕ) : ℝ :=
  ∑ i ∈ range y, ∑ j ∈ range x, weight (i + 1) (j + 1)

theorem main : ∃ y : ℕ → ℕ, Monotone y ∧ Tendsto y atTop atTop ∧
    Tendsto (fun x : ℕ => f x (y x) / (x : ℝ)) atTop (𝓝 1) := by sorry

end OMA.S_mo_434832_c2
