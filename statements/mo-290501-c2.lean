-- corrects: mo-290501
import Mathlib

/-!
# Analytically continuing Euler's partition function: the pentagonal identity over all integers

Source: https://mathoverflow.net/questions/290501 (question body).

The question body quotes Euler's pentagonal theorem as follows: put `p(k) = 0` for integers
`k ≤ -1`, and let `g_i = (3i² - i)/2`; then `∑_{i=0}^∞ (-1)^i p(k - g_i) = 1_{k=0}`.
Euler's theorem sums over all integers `i`, that is over the generalized pentagonal numbers
`0, 1, 2, 5, 7, 12, 15, …`; the printed range `i ≥ 0` drops `g_{-1} = 2, g_{-2} = 7, …`.
This file states the identity with `i` running over all integers, for every `k ≥ 0`, with `p(k)`
the number of partitions of `k` (`Fintype.card (Nat.Partition k)`) and `p(k) = 0` for `k < 0`.
Since `g_i ≥ |i|` for every integer `i`, every term with `|i| > k` vanishes, so the series is the
finite sum over `i ∈ {-k, …, k}`; the sign `(-1)^i` is written `(-1)^|i|`.

Credit: corrected statement: @TataSatyaPratheek.

What was corrected (review issue #294866, following #237550): in the previous edition `mo-290501`
the index ran over `i ≥ 0` only, as printed (that edition is refuted at `k = 2`). The index now
runs over all integers; `p`, the formula for `g_i` and the right-hand side are unchanged.

Not stated here: the question asked (an analytic continuation of `p` compatible with this
identity).
-/

namespace OMA.S_mo_290501_c2

/-- The partition function, extended by `0` to negative integers. -/
noncomputable def p (k : ℤ) : ℕ := if k < 0 then 0 else Fintype.card (Nat.Partition k.toNat)

/-- The generalized pentagonal number `g_i = (3i² - i)/2`, for every integer `i`. -/
def g (i : ℤ) : ℤ := (3 * i ^ 2 - i) / 2

/-- Euler's pentagonal recurrence: `∑_{i ∈ ℤ} (-1)^i p(k - g_i) = 1_{k=0}` for every `k ≥ 0`. -/
theorem main :
    ∀ k : ℕ, ∑ i ∈ Finset.Icc (-(k : ℤ)) k, (-1 : ℤ) ^ i.natAbs * (p ((k : ℤ) - g i) : ℤ) =
      if k = 0 then 1 else 0 := by
  sorry

end OMA.S_mo_290501_c2
