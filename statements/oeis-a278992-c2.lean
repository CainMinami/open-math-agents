-- corrects: oeis-a278992
import Mathlib

/-!
OEIS A278992（https://oeis.org/A278992）给出的简单弦图计数的指数生成函数。
第 n 项是该函数在零点的 n 阶导数。下述猜想沿用 OEIS 的起始下标 1。
-/
namespace OMA.S_oeis_a278992_c2

noncomputable def egf (t : ℝ) : ℝ :=
  let s := Real.sqrt (1 - 2*t)
  let u := Real.exp (-1 - t + s)
  u + u / s - (2 - t) * Real.exp (-t)

noncomputable def a (n : ℕ) : ℝ := iteratedDeriv n egf 0

theorem main : ∀ n : ℕ, 5 ≤ n →
    (2 - (n : ℝ)) * a n + (2 * (n : ℝ)^2 - 8 * n + 7) * a (n - 1)
    + (6 * (n : ℝ)^2 - 18 * n + 11) * a (n - 2)
    + ((n : ℝ) - 1) * (6 * n - 11) * a (n - 3)
    + 2 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * a (n - 4) = 0 := by sorry

end OMA.S_oeis_a278992_c2
