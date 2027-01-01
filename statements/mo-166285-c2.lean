-- corrects: mo-166285
import Mathlib

/-!
MathOverflow 166285, including the author's clarification on answer 167326.
https://mathoverflow.net/questions/166285
https://mathoverflow.net/a/167326#comment423697_167326

第 n 项只能使用从 a₀ 到 aₙ 的系数。所有输入共用同一族规则，
对规则不施加连续性、可计算性或线性条件。
-/

open Filter
open scoped Topology

namespace OMA.S_mo_166285_c2

/-- 是否存在仅从各段系数计算近似值的通用规则，能恢复每个处处收敛的
实幂级数在正无穷处的有限极限？ -/
theorem main :
    ∃ c : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ,
      ∀ (a : ℕ → ℝ) (L : ℝ), (∀ x : ℝ, Summable fun k => a k * x ^ k) →
        Tendsto (fun x : ℝ => ∑' k, a k * x ^ k) atTop (𝓝 L) →
        Tendsto (fun n => c n (fun k => a k.val)) atTop (𝓝 L) := by sorry

end OMA.S_mo_166285_c2
