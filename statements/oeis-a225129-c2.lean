-- corrects: oeis-a225129
import Mathlib

namespace OMA.S_oeis_a225129_c2

open Filter

/-!
Clark Kimberling 的 OEIS A225129 用从 1 开始的下标列出既约分子。
这里从 0 开始，卷积逆的前三项为 1/5、−13/25、84/125。
猜想中的小数对应有理系数的相邻比。下面同时给出既约分母及分子比的极限。
系数比的已有证明见 @meishijin10086 的 oeis-a225129-ratio（PR #338064）。
-/

abbrev IsP1 (k : ℕ) : Prop := k.Prime ∧ k % 4 = 1

/-- 按递增顺序排列的素数 5, 13, 17, 29, 37, …。 -/
noncomputable def p (i : ℕ) : ℕ := Nat.nth IsP1 i

/-- 素数生成函数的乘法逆在次数 n 处的有理系数。 -/
noncomputable def reciprocal (n : ℕ) : ℚ :=
  PowerSeries.coeff n (PowerSeries.mk (fun i => (p i : ℚ)))⁻¹

theorem main :
    (∀ n, (reciprocal n).den = 5 ^ (n + 1) ∧ (reciprocal n).num ≠ 0) ∧
    ∃ L : ℝ, -1.59045463062283 < L ∧ L ≤ -1.59045463062282 ∧
      Tendsto (fun n => (reciprocal (n + 1) : ℝ) / (reciprocal n : ℝ)) atTop (nhds L) ∧
      Tendsto (fun n => ((reciprocal (n + 1)).num : ℝ) / ((reciprocal n).num : ℝ))
        atTop (nhds (5 * L)) := by sorry

end OMA.S_oeis_a225129_c2
