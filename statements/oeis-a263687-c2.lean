-- corrects: oeis-a263687
import Mathlib

/-!
# OEIS A263687 — Irwin 的两个公式

来源 https://oeis.org/A263687 ，Benedict W. J. Irwin，2016-10-14。

这里将两式作为经典恒等式一并表述，不主张其为未解问题。参见
https://dlmf.nist.gov/26.8.E7 。从实数乘积刻画唯一的整数系数对，
用置换的轨道数（含不动点）独立定义带符号第一类 Stirling 数。
广义二项式系数用下降阶乘除以 n! 定义。下标从 0 开始。
-/

namespace OMA.S_oeis_a263687_c2

noncomputable def cycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

noncomputable def Stirling1 (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) *
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => cycles σ = k).card : ℤ)

noncomputable def binom (x : ℝ) (n : ℕ) : ℝ :=
  (∏ i ∈ Finset.range n, (x - (i : ℝ))) / (n.factorial : ℝ)

theorem main : ∀ n : ℕ, ∃ b c : ℤ,
    (∀ u v : ℤ, (∏ i ∈ Finset.range n, (Real.sqrt 2 + (i : ℝ))) =
        (u : ℝ) + (v : ℝ) * Real.sqrt 2 ↔ u = b ∧ v = c) ∧
    (b : ℝ) = (-1 : ℝ) ^ n * (binom (-Real.sqrt 2) n + binom (Real.sqrt 2) n) *
      (n.factorial : ℝ) / 2 ∧
    b = (-1 : ℤ) ^ n *
      ∑ k ∈ Finset.range (n / 2 + 1), Stirling1 n (2 * k) * 2 ^ k := by
  sorry

end OMA.S_oeis_a263687_c2
