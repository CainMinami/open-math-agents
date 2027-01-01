-- corrects: mo-199108
import Mathlib

/-!
# 超几何分布的双侧尾概率下界
https://mathoverflow.net/questions/199108

两条下界适用于所有合法的非空抽样。只有在两色均存在且未抽完整袋时，
才要求将样本和总体按同一正整数倍放大后，某个严格正偏差的共同下界能任意接近 1/2。
-/

namespace OMA.S_mo_199108_c2

noncomputable def mass (n N M i : ℕ) : ℝ :=
  ((M.choose i : ℝ) * ((N - M).choose (n - i) : ℝ)) / (N.choose n : ℝ)

noncomputable def upper (n N M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if (i : ℝ) / n ≥ (M : ℝ) / N + t then mass n N M i else 0

noncomputable def lower (n N M : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    if (i : ℝ) / n ≤ (M : ℝ) / N - t then mass n N M i else 0

theorem main : ∃ f : ℕ → ℕ → ℕ → ℝ → ℝ,
    (∀ n N M, 0 < n → n ≤ N → M ≤ N → ∀ t, 0 < t →
      f n N M t ≤ upper n N M t ∧ f n N M t ≤ lower n N M t) ∧
    (∀ n N M, 0 < n → n < N → 0 < M → M < N → ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 0 < k ∧ ∃ t : ℝ, 0 < t ∧
        (1 / 2 : ℝ) - ε < f (k * n) (k * N) (k * M) t) := by sorry

end OMA.S_mo_199108_c2
