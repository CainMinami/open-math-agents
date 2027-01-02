-- corrects: oeis-a228488
import Mathlib

/-!
# OEIS A228488 与 A228487 猜想 (2)

https://oeis.org/A228488 和 https://oeis.org/A228487

按原条目的算法和示例，在比值 x = u/v 上做加速 Euclidean 步。
取最近整数 a，恰好半整数时向下取整。若余数非零，下一比值为
v / |u - av|，取补余数时记 true，否则记 false。
none 表示已终止，故整数的迹为空字。非平方数的结论同时要求
从首位起有正周期，且任意正有理逼近的有限迹逐位稳定到该无限字。
-/

namespace OMA.S_oeis_a228488_c2

noncomputable def nearest (x : ℝ) : ℤ := ⌈x - 1 / 2⌉

noncomputable def step (x : ℝ) : ℝ := |x - nearest x|⁻¹

noncomputable def digit (x : ℝ) : Option Bool :=
  if x = nearest x then none else some (decide (x < (nearest x : ℝ)))

noncomputable def traceWord (x : ℝ) (i : ℕ) : Option Bool :=
  digit (step^[i] x)

open Filter Topology

theorem main : ∀ n : ℕ, 0 < n →
    (IsSquare n → ∀ i, traceWord (Real.sqrt n) i = none) ∧
    (¬ IsSquare n → ∃ (w : ℕ → Bool) (L : ℕ), 0 < L ∧ Function.Periodic w L ∧
      (∀ i, traceWord (Real.sqrt n) i = some (w i)) ∧
      ∀ p q : ℕ → ℕ, (∀ k, 0 < p k) → (∀ k, 0 < q k) →
        Tendsto (fun k => (p k : ℝ) / q k) atTop (𝓝 (Real.sqrt n)) →
        ∀ i, ∀ᶠ k in atTop, traceWord ((p k : ℝ) / q k) i = some (w i)) := by
  sorry

end OMA.S_oeis_a228488_c2
