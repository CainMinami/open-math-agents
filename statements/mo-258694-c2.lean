-- corrects: mo-258694
import Mathlib

/-!
# Applicability of results about prime gaps

https://mathoverflow.net/questions/258694/applicability-of-results-about-prime-gaps

原题最后问 “Maybe there are some other results with calculated $x_0$?”
这里给出 Nagura 素数间隙定理的反向区间版本，并确定最小整数阈值。
对整数 x，闭区间 [x - x/6, x] 含有素数 p 的条件等价于 5*x ≤ 6*p 且 p ≤ x。
这也给出了相邻素数的间隙上界，取 x 为较大素数减一即可。
该区间渐近宽于原题举例的 Baker–Harman–Pintz 区间，阈值 28 只适用于此处的比例。

J. Nagura, On The Interval Containing At Least One Prime Number (1952)
https://doi.org/10.3792/pja/1195570997
-/

namespace OMA.S_mo_258694_c2

theorem main : ∀ x₀ : ℕ,
    (∀ x : ℕ, x₀ < x → ∃ p : ℕ, p.Prime ∧ 5 * x ≤ 6 * p ∧ p ≤ x) ↔
      28 ≤ x₀ := by sorry

end OMA.S_mo_258694_c2
