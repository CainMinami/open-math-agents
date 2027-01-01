-- corrects: oeis-a185095
import Mathlib

/-!
# A185095 的三个猜想

原题 https://oeis.org/A185095 与 https://oeis.org/A198632 。
沿用 PR #10230 的原声明及 @arod19 的修订。
根据 S. Barbero, JIS 17 (2014), 14.3.8, Proposition 2
(https://cs.uwaterloo.ca/journals/JIS/VOL17/Barbero/barbero15.pdf)，论文中从零开始的
第 n 行对应这里的 q = n + 1。因此余弦和共有 q 项，列号 k 只决定幂次。
第三式使用 A198632 的矩形表 w(m, 2k)，即 m 个顶点的路径图上的闭游走总数。
-/

namespace OMA.S_oeis_a185095_c2

noncomputable def term (q r : ℕ) : PowerSeries ℝ :=
  PowerSeries.C ((-1:ℝ)^r * (2*q-r).choose r) * PowerSeries.X^r

noncomputable def row (q : ℕ) : PowerSeries ℝ :=
  (∑ r ∈ Finset.range q, PowerSeries.C ((q-r:ℕ):ℝ) * term q r) *
    (∑ r ∈ Finset.range (q+1), term q r)⁻¹

noncomputable def R (q k : ℕ) : ℝ := PowerSeries.coeff k (row q)

noncomputable def walks (m k : ℕ) : ℕ := by
  classical
  exact Matrix.trace (((SimpleGraph.pathGraph m).adjMatrix ℕ)^(2*k))

theorem main :
    (∀ q k : ℕ, 1 ≤ q → R q k =
      2^(2*k) * ∑ j ∈ Finset.range q, Real.cos (((j:ℝ)+1)*Real.pi/(2*q+1))^(2*k)) ∧
    (∀ k : ℕ, ∃ H : Polynomial ℝ,
      PowerSeries.mk (fun q => R (q+1) k) * (1-PowerSeries.X)^2 = (H : PowerSeries ℝ)) ∧
    (∀ q k : ℕ, 1 ≤ q → 2*R q k = walks (2*q) k) := by
  sorry

end OMA.S_oeis_a185095_c2

